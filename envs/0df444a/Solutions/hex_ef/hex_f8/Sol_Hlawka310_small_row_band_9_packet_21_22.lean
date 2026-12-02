-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_21_22
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:05:53.553635+00:00
-- url     : https://prove2.me/submissions/692d7970-5d03-4f23-b36f-21596bde39fb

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

def smallRowParametersB9T21Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)],![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(7262174273129/8000000000000:ℚ),(2819190273129/8000000000000:ℚ),(29631/200000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071)⟩,⟨powerIntervalFromScaled (2151023900687231/500000000000000000:ℚ) (3574058351,3614706703), powerIntervalFromScaled (78144624415146549/125000000000000000:ℚ) (5044677770761,5049598703634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (126245720258590771/250000000000000000:ℚ) (3696464538517,3701710137918), powerIntervalFromScaled (886672134326396209/1000000000000000000:ℚ) (8392871541050,8394967059117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388), powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352)⟩,⟨powerIntervalFromScaled (118542618306490771/250000000000000000:ℚ) (3372557755467,3377785055509), powerIntervalFromScaled (882147595185596209/1000000000000000000:ℚ) (8330560974004,8332729413410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/401523000:ℚ) (4623603787,4787841779), powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425)⟩,⟨powerIntervalFromScaled (115159878404665771/250000000000000000:ℚ) (3233291323972,3238497361767), powerIntervalFromScaled (881799848440596209/1000000000000000000:ℚ) (8325777939177,8327951948762)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444)⟩,⟨powerIntervalFromScaled (209123468221916113/250000000000000000:ℚ) (7710057797735,7712915370580), powerIntervalFromScaled (230748731494487687/250000000000000000:ℚ) (8898331667401,8899811734516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352), powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562)⟩,⟨powerIntervalFromScaled (199145735518966113/250000000000000000:ℚ) (7180108438393,7183498464537), powerIntervalFromScaled (223126607836662687/250000000000000000:ℚ) (8473434199304,8475434460581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/803046000:ℚ) (656485631821,664662955425), powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948)⟩,⟨powerIntervalFromScaled (194282612209316113/250000000000000000:ℚ) (6926138179436,6929763879747), powerIntervalFromScaled (219771906980037687/250000000000000000:ℚ) (8288502641852,8290719926969)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444), powerIntervalFromScaled (584166857/2141456000:ℚ) (573879970721,581383617562)⟩,⟨powerIntervalFromScaled (177015824127598619/200000000000000000:ℚ) (8370916444309,8373037731548), powerIntervalFromScaled (928822343144896449/1000000000000000000:ℚ) (8980283148552,8981659518627)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562), powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113)⟩,⟨powerIntervalFromScaled (168156797856578619/200000000000000000:ℚ) (7767723591500,7770520031911), powerIntervalFromScaled (889232228198796449/1000000000000000000:ℚ) (8428192787297,8430246676609)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/3212184000:ℚ) (1023586926943,1034246746948), powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441)⟩,⟨powerIntervalFromScaled (163591221650018619/200000000000000000:ℚ) (7462437122353,7465550165388), powerIntervalFromScaled (869901198138996449/1000000000000000000:ℚ) (8162639701527,8165001340581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (584166857/2141456000:ℚ) (573879970721,581383617562), powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380)⟩,⟨powerIntervalFromScaled (896496025780240109/1000000000000000000:ℚ) (8528663058046,8530597386603), powerIntervalFromScaled (117495970575327571/125000000000000000:ℚ) (9137676378028,9138850614490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12105316877/34263296000:ℚ) (1013732694004,1024334931113), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129)⟩,⟨powerIntervalFromScaled (847949989605340109/1000000000000000000:ℚ) (7864345517912,7867038164267), powerIntervalFromScaled (111997811534290071/125000000000000000:ℚ) (8521547792152,8523490643613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (497627963/1284873600:ℚ) (1240788087868,1252613741441), powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264)⟩,⟨powerIntervalFromScaled (821465716991840109/1000000000000000000:ℚ) (7509122498127,7512188258984), powerIntervalFromScaled (109159619110990071/125000000000000000:ℚ) (8208820612149,8211129604259)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380), powerIntervalFromScaled (1376724151/4282912000:ℚ) (823449776041,832848557679)⟩,⟨powerIntervalFromScaled (912786259776678621/1000000000000000000:ℚ) (8755335443721,8756993872453), powerIntervalFromScaled (29235154953496089/31250000000000000:ℚ) (9074833302997,9076088712655)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129), powerIntervalFromScaled (5472194187/13705318400:ℚ) (1326780915897,1339018238204)⟩,⟨powerIntervalFromScaled (862169291724178621/1000000000000000000:ℚ) (8057174247435,8059654720951), powerIntervalFromScaled (866477154916577/976562500000000:ℚ) (8401151996098,8403237773975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/1606092000:ℚ) (1480964849897,1493877554264), powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551)⟩,⟨powerIntervalFromScaled (833750423189478621/1000000000000000000:ℚ) (7673252280222,7676148550512), powerIntervalFromScaled (26903397997783589/31250000000000000:ℚ) (8040020705285,8042520321655)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376724151/4282912000:ℚ) (823449776041,832848557679), powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675)⟩,⟨powerIntervalFromScaled (915019574903184417/1000000000000000000:ℚ) (8786556148070,8788175916439), powerIntervalFromScaled (937717415381162577/1000000000000000000:ℚ) (9105828408362,9107043859368)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5472194187/13705318400:ℚ) (1326780915897,1339018238204), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467)⟩,⟨powerIntervalFromScaled (862370195423984417/1000000000000000000:ℚ) (8059909187491,8062386604086), powerIntervalFromScaled (887384301395562577/1000000000000000000:ℚ) (8402692538376,8404776502852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5601450941/12848736000:ℚ) (1609786525085,1623206923551), powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594)⟩,⟨powerIntervalFromScaled (831945268911284417/1000000000000000000:ℚ) (7649064863498,7651986427762), powerIntervalFromScaled (859083740476762577/1000000000000000000:ℚ) (8015206630651,8017733846598)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675), powerIntervalFromScaled (1515651109/4282912000:ℚ) (1017401091094,1028024815309)⟩,⟨powerIntervalFromScaled (91610446193701873/100000000000000000:ℚ) (8801734929620,8803335845147), powerIntervalFromScaled (234692355169102863/250000000000000000:ℚ) (9120712528825,9121908737946)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467), powerIntervalFromScaled (88383587167/205579776000:ℚ) (1561207820424,1574442504648)⟩,⟨powerIntervalFromScaled (86146269300311873/100000000000000000:ℚ) (8047557497158,8050048709096), powerIntervalFromScaled (221598251985702863/250000000000000000:ℚ) (8389023286814,8391123327573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904920689/6424368000:ℚ) (1744490114616,1758391088594), powerIntervalFromScaled (1203646363/2569747200:ℚ) (1885118753991,1899470831819)⟩,⟨powerIntervalFromScaled (82895986028601873/100000000000000000:ℚ) (7609115694450,7612078796962), powerIntervalFromScaled (214020877523402863/250000000000000000:ℚ) (7974465436214,7977037729460)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (861561940292,871216541122), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (1515651109/4282912000:ℚ) (1017401091094,1028024815309), powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295)⟩,⟨powerIntervalFromScaled (458020447472356591/500000000000000000:ℚ) (8800845329899,8802447351384), powerIntervalFromScaled (93868093560723903/100000000000000000:ℚ) (9119460319164,9120658148449)⟩⟩,
    ⟨⟨powerIntervalFromScaled (88383587167/205579776000:ℚ) (1561207820424,1574442504648), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713)⟩,⟨powerIntervalFromScaled (429724085301456591/500000000000000000:ℚ) (8020159787944,8022681503441), powerIntervalFromScaled (88430026267423903/100000000000000000:ℚ) (8360188698672,8362322547506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1203646363/2569747200:ℚ) (1885118753991,1899470831819), powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032)⟩,⟨powerIntervalFromScaled (412397602585506591/500000000000000000:ℚ) (7553496152154,7556516589089), powerIntervalFromScaled (85190916931753903/100000000000000000:ℚ) (7917888980753,7920523380221)⟩⟩]))

private theorem firstLRLRLChecked : firstLRLRL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def firstLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295), powerIntervalFromScaled (1654578067/4282912000:ℚ) (1233916711702,1245708319972)⟩,⟨powerIntervalFromScaled (228707304202244511/250000000000000000:ℚ) (8783893672749,8785516744206), powerIntervalFromScaled (937452339516879907/1000000000000000000:ℚ) (9102079229125,9103299521537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713), powerIntervalFromScaled (94684261529/205579776000:ℚ) (1816579032780,1830717458241)⟩,⟨powerIntervalFromScaled (214082075745519511/250000000000000000:ℚ) (7977787126708,7980355755806), powerIntervalFromScaled (881107927172479907/1000000000000000000:ℚ) (8316263564921,8318448643036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1556655563/3212184000:ℚ) (2031714357713,2046485767032), powerIntervalFromScaled (6435012689/12848736000:ℚ) (2184317694410,2199474411716)⟩,⟨powerIntervalFromScaled (204863151908644511/250000000000000000:ℚ) (7482332633708,7485425577582), powerIntervalFromScaled (846562176209079907/1000000000000000000:ℚ) (7845603876272,7848316788175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (691292713597,699739262698), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/4282912000:ℚ) (1233916711702,1245708319972), powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538)⟩,⟨powerIntervalFromScaled (456235070715504619/500000000000000000:ℚ) (8750919071985,8752582956698), powerIntervalFromScaled (233771108140690939/250000000000000000:ℚ) (9068609517091,9069872932260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (94684261529/205579776000:ℚ) (1816579032780,1830717458241), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165)⟩,⟨powerIntervalFromScaled (426052531834154619/500000000000000000:ℚ) (7920541187614,7923172688472), powerIntervalFromScaled (219204550113740939/250000000000000000:ℚ) (8257353174943,8259606440729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6435012689/12848736000:ℚ) (2184317694410,2199474411716), powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603)⟩,⟨powerIntervalFromScaled (406466838912254619/500000000000000000:ℚ) (7395786954380,7398966778499), powerIntervalFromScaled (210011083572990939/250000000000000000:ℚ) (7757771878565,7760578912580)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (56004183559943051/62500000000000000:ℚ) (8522717687980,8524659138681), powerIntervalFromScaled (939199464269215623/1000000000000000000:ℚ) (9126799122333,9127987452871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340)⟩,⟨powerIntervalFromScaled (52006895349236801/62500000000000000:ℚ) (7651275477531,7654194734562), powerIntervalFromScaled (879054655754615623/1000000000000000000:ℚ) (8288049812851,8290267622225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3321701563/6424368000:ℚ) (2342968455014,2358474252603), powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072)⟩,⟨powerIntervalFromScaled (49257953650911801/62500000000000000:ℚ) (7069359526532,7072853922796), powerIntervalFromScaled (839978829033515623/1000000000000000000:ℚ) (7756890728661,7759698699785)⟩⟩])

private theorem firstLRLRRChecked : firstLRLRR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split firstLRLRL firstLRLRR

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split firstLRLRLChecked firstLRLRRChecked

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160)⟩,⟨powerIntervalFromScaled (427260290260873787/500000000000000000:ℚ) (7953267659930,7955863289964), powerIntervalFromScaled (939137833273173797/1000000000000000000:ℚ) (9125926753976,9127116214077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861)⟩,⟨powerIntervalFromScaled (391979026175823787/500000000000000000:ℚ) (7014952085235,7018496852877), powerIntervalFromScaled (875370562889173797/1000000000000000000:ℚ) (8237502561493,8239778669463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/1606092:ℚ) (2678565990192,2694652669072), powerIntervalFromScaled (1973436437/3212184000:ℚ) (3423970402025,3440691816790)⟩,⟨powerIntervalFromScaled (364730428329373787/500000000000000000:ℚ) (6316053855040,6320190527643), powerIntervalFromScaled (831467764833173797/1000000000000000000:ℚ) (7642670750301,7645598983024)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160), powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315)⟩,⟨powerIntervalFromScaled (101592476397711419/125000000000000000:ℚ) (7393218006537,7396400387587), powerIntervalFromScaled (112321128352757871/125000000000000000:ℚ) (8557404450049,8559304265291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069)⟩,⟨powerIntervalFromScaled (92048932863286419/125000000000000000:ℚ) (6403653239785,6407721521524), powerIntervalFromScaled (103515893260195371/125000000000000000:ℚ) (7597984453230,7600959076640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1973436437/3212184000:ℚ) (3423970402025,3440691816790), powerIntervalFromScaled (1090913437/1606092000:ℚ) (4270155780076,4286704236333)⟩,⟨powerIntervalFromScaled (83771888697486419/125000000000000000:ℚ) (5582416274860,5587055340566), powerIntervalFromScaled (96708499002145371/125000000000000000:ℚ) (6881234099359,6884900103220)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (421607230257712769/500000000000000000:ℚ) (7800452593716,7803214066228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (383455837584312769/500000000000000000:ℚ) (6793876610289,6797619823982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/1606092000:ℚ) (4270155780076,4286704236333), powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993)⟩,⟨powerIntervalFromScaled (243599591417867907/500000000000000000:ℚ) (3508381424180,3513621561894), powerIntervalFromScaled (350337210996312769/500000000000000000:ℚ) (5956288774500,5960687913977)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231610917500233887/250000000000000000:ℚ) (8946803214607,8948222077545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210268908274908887/250000000000000000:ℚ) (7771648622234,7774440879457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6272904731758,6286215840993), powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (186883600823033887/250000000000000000:ℚ) (6545284512194,6549238619816)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (89889427/66920500:ℚ) (19083026894536,19139419291037)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (540824137922996209/1000000000000000000:ℚ) (4084734746650,4089949212956)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091)⟩,⟨powerIntervalFromScaled (38570730066629513/500000000000000000:ℚ) (239441882044,240718576864), powerIntervalFromScaled (608773808628396209/1000000000000000000:ℚ) (4853265196976,4858267184931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18611991051770,18664861249153), powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924)⟩,⟨powerIntervalFromScaled (165318606993329513/500000000000000000:ℚ) (1994700232286,1999287486547), powerIntervalFromScaled (918238845711696209/1000000000000000000:ℚ) (8831621303202,8833184989466)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (89889427/66920500:ℚ) (19083026894536,19139419291037), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (45007124653690771/250000000000000000:ℚ) (822838184923,825771735902), powerIntervalFromScaled (407862119751347427/500000000000000000:ℚ) (7432795966499,7435938813991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11689756467/8565824000:ℚ) (19757388229812,19818915998091), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026)⟩,⟨powerIntervalFromScaled (61866158035590771/250000000000000000:ℚ) (1307911919738,1311708375447), powerIntervalFromScaled (433067819198397427/500000000000000000:ℚ) (8111222664172,8113642481837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2341256059/1606092000:ℚ) (22827371409905,22913566368924), powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791)⟩,⟨powerIntervalFromScaled (138615737537915771/250000000000000000:ℚ) (4235643007845,4240830891522), powerIntervalFromScaled (617736700836647427/500000000000000000:ℚ) (13601157023415,13607127661094)⟩⟩])

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (1646621269/1070728000:ℚ) (25665095731681,25775792927696)⟩,⟨powerIntervalFromScaled (491991428700541411/1000000000000000000:ℚ) (3558761451731,3564004430228), powerIntervalFromScaled (106378799014121549/125000000000000000:ℚ) (7905994673470,7908642056728)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026), powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354)⟩,⟨powerIntervalFromScaled (541977286553341411/1000000000000000000:ℚ) (4097427356551,4102639888966), powerIntervalFromScaled (111347603872346549/125000000000000000:ℚ) (8449581195202,8451609774194)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79676453/50190375:ℚ) (27514011720652,27641462231791), powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808)⟩,⟨powerIntervalFromScaled (908057492113341411/1000000000000000000:ℚ) (8689344585374,8691084208021), powerIntervalFromScaled (161527714665521549/125000000000000000:ℚ) (14519269919949,14526997595397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1646621269/1070728000:ℚ) (25665095731681,25775792927696), powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487)⟩,⟨powerIntervalFromScaled (597061354530490937/1000000000000000000:ℚ) (4717854198847,4722907057207), powerIntervalFromScaled (490505961390520529/500000000000000000:ℚ) (9724618875278,9725005822411)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5305970023/3426329600:ℚ) (26059080173677,26173297316354), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772)⟩,⟨powerIntervalFromScaled (636459798730090937/1000000000000000000:ℚ) (5178079137923,5182937439564), powerIntervalFromScaled (504408721254770529/500000000000000000:ℚ) (10128510314428,10128694865976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5307683429/3212184000:ℚ) (30036482237184,30187706179808), powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510)⟩,⟨powerIntervalFromScaled (1034200005080790937/1000000000000000000:ℚ) (10501297468193,10502030452645), powerIntervalFromScaled (721910321291670529/500000000000000000:ℚ) (17061580828853,17074592421703)⟩⟩])

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  by decide +kernel

private def firstRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487), powerIntervalFromScaled (140065319/85658240:ℚ) (29356184919703,29500897552779)⟩,⟨powerIntervalFromScaled (77289892666871549/100000000000000000:ℚ) (6871272641039,6874947529343), powerIntervalFromScaled (981764797992361673/1000000000000000000:ℚ) (9735491739094,9735863616777)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772), powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726)⟩,⟨powerIntervalFromScaled (80044718614091549/100000000000000000:ℚ) (7230899984003,7234241328382), powerIntervalFromScaled (1003111309387061673/1000000000000000000:ℚ) (10045287391998,10045352160738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2758036933/1606092000:ℚ) (32679616582888,32856798854510), powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287)⟩,⟨powerIntervalFromScaled (123127373266621549/100000000000000000:ℚ) (13533960166184,13539805615456), powerIntervalFromScaled (1455446190843161673/1000000000000000000:ℚ) (17261769561588,17275221371717)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (140065319/85658240:ℚ) (29356184919703,29500897552779), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515)⟩,⟨powerIntervalFromScaled (828874089611358111/1000000000000000000:ℚ) (7607968925777,7610933216272), powerIntervalFromScaled (1044579643463765943/1000000000000000000:ℚ) (10654948558547,10655913132678)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56210037411/34263296000:ℚ) (29567633904321,29714362666726), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937)⟩,⟨powerIntervalFromScaled (850018988073158111/1000000000000000000:ℚ) (7892312193562,7894974481069), powerIntervalFromScaled (1059140166005965943/1000000000000000000:ℚ) (10871661208563,10872957793863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11240538169/6424368000:ℚ) (34046710732605,34237711481287), powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335)⟩,⟨powerIntervalFromScaled (1297926670901558111/1000000000000000000:ℚ) (14612600152465,14620511177145), powerIntervalFromScaled (1529175482345765943/1000000000000000000:ℚ) (18548191258849,18564549545229)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515), powerIntervalFromScaled (3640559933/2141456000:ℚ) (31967249802196,32137335382854)⟩,⟨powerIntervalFromScaled (221256232016083271/250000000000000000:ℚ) (8370169873191,8372292035257), powerIntervalFromScaled (276905199826044103/250000000000000000:ℚ) (11602962171707,11605424011401)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937), powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337)⟩,⟨powerIntervalFromScaled (224861294706008271/250000000000000000:ℚ) (8569561082672,8571446258583), powerIntervalFromScaled (278766610513119103/250000000000000000:ℚ) (11716586009626,11719234918733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5724464303/3212184000:ℚ) (35444301079298,35649690300335), powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377)⟩,⟨powerIntervalFromScaled (341198563510808271/250000000000000000:ℚ) (15720319216591,15730470016813), powerIntervalFromScaled (400793056764119103/250000000000000000:ℚ) (19867946873556,19887419588005)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3640559933/2141456000:ℚ) (31967249802196,32137335382854), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (470672490109687231/500000000000000000:ℚ) (9157184548171,9158333461008), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34986157319/20557977600:ℚ) (32040975136935,32211791810337), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (474358756846637231/500000000000000000:ℚ) (9261837444650,9262849500668), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11657319043/6424368000:ℚ) (36872494251373,37092849660377), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (715934712568537231/500000000000000000:ℚ) (16856546563883,16869110766475), powerIntervalFromScaled (1677428297901375177/1000000000000000000:ℚ) (21220463153280,21243257736642)⟩⟩]))

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T21Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T21Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847)⟩,⟨powerIntervalFromScaled (48918336519115771/250000000000000000:ℚ) (929030884550,932181786751), powerIntervalFromScaled (246157814165447427/500000000000000000:ℚ) (3562177828418,3567420962596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386), powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804)⟩,⟨powerIntervalFromScaled (74335399645190771/250000000000000000:ℚ) (1708964918923,1713272452443), powerIntervalFromScaled (290382606133397427/500000000000000000:ℚ) (4531461647052,4536575438923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/1070728000:ℚ) (1571916384685,1585192592516), powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798)⟩,⟨powerIntervalFromScaled (68916544570340771/250000000000000000:ℚ) (1530561660481,1534660596425), powerIntervalFromScaled (284757770012847427/500000000000000000:ℚ) (4404172194930,4409321349071)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401)⟩,⟨powerIntervalFromScaled (169490269784779513/500000000000000000:ℚ) (2068438899502,2073088499497), powerIntervalFromScaled (119975264782210317/250000000000000000:ℚ) (3432091685886,3437325554347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514)⟩,⟨powerIntervalFromScaled (223117667329129513/500000000000000000:ℚ) (3087077256681,3092251762558), powerIntervalFromScaled (145360013484285317/250000000000000000:ℚ) (4539133519088,4544245015441)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3420234299/6424368000:ℚ) (2498595680996,2514396308798), powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045)⟩,⟨powerIntervalFromScaled (209054668202579513/500000000000000000:ℚ) (2807778624285,2812865038908), powerIntervalFromScaled (139951719190110317/250000000000000000:ℚ) (4295237594433,4300412855270)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401), powerIntervalFromScaled (674240251/1007744000:ℚ) (4130682359222,4147316269185)⟩,⟨powerIntervalFromScaled (393099750334494803/1000000000000000000:ℚ) (2566517409490,2571495948159), powerIntervalFromScaled (463081825166842527/1000000000000000000:ℚ) (3258292254461,3263502728376)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514), powerIntervalFromScaled (59760924863/102789888000:ℚ) (3032684403470,3049176391871)⟩,⟨powerIntervalFromScaled (502913738065894803/1000000000000000000:ℚ) (3674423087308,3679668765776), powerIntervalFromScaled (570283436531542527/1000000000000000000:ℚ) (4412824694988,4417971609706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (499341369/856582400:ℚ) (3050580443247,3067087724045), powerIntervalFromScaled (919405471/1511616000:ℚ) (3349225027603,3365919087334)⟩,⟨powerIntervalFromScaled (471239468519594803/1000000000000000000:ℚ) (3342234631068,3347458011507), powerIntervalFromScaled (542187147765942527/1000000000000000000:ℚ) (4099738608615,4104950782845)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (674240251/1007744000:ℚ) (4130682359222,4147316269185), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (200351401205847831/500000000000000000:ℚ) (2639141864068,2644156144797), powerIntervalFromScaled (469193972897096209/1000000000000000000:ℚ) (3321123599631,3326344019950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (59760924863/102789888000:ℚ) (3032684403470,3049176391871), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (256457922057897831/500000000000000000:ℚ) (3781351768144,3786595323387), powerIntervalFromScaled (578993768472296209/1000000000000000000:ℚ) (4511342528550,4516462252347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (919405471/1511616000:ℚ) (3349225027603,3365919087334), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515)⟩,⟨powerIntervalFromScaled (238737611465897831/500000000000000000:ℚ) (3406850296701,3412081561461), powerIntervalFromScaled (547339706058996209/1000000000000000000:ℚ) (4156612911489,4161815689373)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259)⟩,⟨powerIntervalFromScaled (101154210626541113/250000000000000000:ℚ) (2676775652819,2681807329219), powerIntervalFromScaled (9432558005177247/20000000000000000:ℚ) (3346248269675,3351472191358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464)⟩,⟨powerIntervalFromScaled (129766478996416113/250000000000000000:ℚ) (3847575314560,3852815386459), powerIntervalFromScaled (11677322931217247/20000000000000000:ℚ) (4566747891306,4571850972427)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3663144840367,3679904705515), powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158)⟩,⟨powerIntervalFromScaled (119909722954066113/250000000000000000:ℚ) (3429360960000,3434594559578), powerIntervalFromScaled (10968677986459247/20000000000000000:ℚ) (4168722275538,4173922909129)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259), powerIntervalFromScaled (24783158639/34263296000:ℚ) (4903662154805,4919571376367)⟩,⟨powerIntervalFromScaled (421171689716318721/1000000000000000000:ℚ) (2837784031684,2842881742317), powerIntervalFromScaled (227862513993801351/500000000000000000:ℚ) (3183167167121,3188363478900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464), powerIntervalFromScaled (43865113137/68526592000:ℚ) (3747764249413,3764520468831)⟩,⟨powerIntervalFromScaled (536676780469918721/1000000000000000000:ℚ) (4039187332012,4044408274226), powerIntervalFromScaled (285119471416701351/500000000000000000:ℚ) (4412323203861,4417470249034)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5643065627/8565824000:ℚ) (3992464831360,4009162317158), powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763)⟩,⟨powerIntervalFromScaled (495173439176718721/1000000000000000000:ℚ) (3592337500171,3597581806655), powerIntervalFromScaled (265403001560701351/500000000000000000:ℚ) (3974987308200,3980216133777)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (24783158639/34263296000:ℚ) (4903662154805,4919571376367), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507)⟩,⟨powerIntervalFromScaled (52527157785360109/125000000000000000:ℚ) (2828421683125,2833515917920), powerIntervalFromScaled (113592493905437687/250000000000000000:ℚ) (3169389866660,3174583308769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43865113137/68526592000:ℚ) (3747764249413,3764520468831), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601)⟩,⟨powerIntervalFromScaled (67092073959185109/125000000000000000:ℚ) (4039843056421,4045063910576), powerIntervalFromScaled (142489941540237687/250000000000000000:ℚ) (4409176994722,4414324856480)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34508045699/51394944000:ℚ) (4162937858584,4179553881763), powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767)⟩,⟨powerIntervalFromScaled (61637651644610109/125000000000000000:ℚ) (3570460487254,3575703979491), powerIntervalFromScaled (132110601310962687/250000000000000000:ℚ) (3949231334034,3954462908388)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507), powerIntervalFromScaled (25526754681/34263296000:ℚ) (5233186669812,5248613121132)⟩,⟨powerIntervalFromScaled (83671234056198619/200000000000000000:ℚ) (2810193433669,2815280774233), powerIntervalFromScaled (452107508765320011/1000000000000000000:ℚ) (3146428359911,3151616829519)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601), powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104)⟩,⟨powerIntervalFromScaled (107169526796758619/200000000000000000:ℚ) (4030100640938,4035322787802), powerIntervalFromScaled (568731397106820011/1000000000000000000:ℚ) (4395342129365,4400493543920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8789424409/12848736000:ℚ) (4337306021118,4353805912767), powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441)⟩,⟨powerIntervalFromScaled (98004854170018619/200000000000000000:ℚ) (3538053831218,3543295765915), powerIntervalFromScaled (525073235366620011/1000000000000000000:ℚ) (3912608577894,3917843648302)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (25526754681/34263296000:ℚ) (5233186669812,5248613121132), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396)⟩,⟨powerIntervalFromScaled (103897927158784051/250000000000000000:ℚ) (2783185541568,2788262357107), powerIntervalFromScaled (448941223852096449/1000000000000000000:ℚ) (3114382138183,3119563268290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27284947057/41115955200:ℚ) (4057028034555,4073698484104), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999)⟩,⟨powerIntervalFromScaled (133503220868709051/250000000000000000:ℚ) (4010016266443,4015240972297), powerIntervalFromScaled (566557087377796449/1000000000000000000:ℚ) (4370886775251,4376044318079)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11935783191/17131648000:ℚ) (4515583876469,4531932115441), powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412)⟩,⟨powerIntervalFromScaled (121486341208384051/250000000000000000:ℚ) (3495237472561,3500476700154), powerIntervalFromScaled (520701503186396449/1000000000000000000:ℚ) (3865247775683,3870486642323)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694)⟩,⟨powerIntervalFromScaled (411927302248840109/1000000000000000000:ℚ) (2747511778226,2752574118394), powerIntervalFromScaled (444874861921077007/1000000000000000000:ℚ) (3073377357152,3078548409911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540)⟩,⟨powerIntervalFromScaled (531235452764240109/1000000000000000000:ℚ) (3979672624730,3984900924665), powerIntervalFromScaled (563440240443677007/1000000000000000000:ℚ) (4335905023721,4341070993532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3645700151/5139494400:ℚ) (4697785768493,4713945991412), powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309)⟩,⟨powerIntervalFromScaled (480867387887340109/1000000000000000000:ℚ) (3442162815457,3447397648834), powerIntervalFromScaled (515330374154377007/1000000000000000000:ℚ) (3807308275974,3812550661242)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119)⟩,⟨powerIntervalFromScaled (101841628492254523/250000000000000000:ℚ) (2703313633165,2708357122246), powerIntervalFromScaled (54989039726202571/125000000000000000:ℚ) (3023567046129,3028724807559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593)⟩,⟨powerIntervalFromScaled (131879649680404523/250000000000000000:ℚ) (3939178949845,3944411532183), powerIntervalFromScaled (69923052555815071/125000000000000000:ℚ) (4290516936914,4295693240816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37106653447/51394944000:ℚ) (4883925834319,4899860845309), powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069)⟩,⟨powerIntervalFromScaled (118698345143504523/250000000000000000:ℚ) (3379013184589,3384241268787), powerIntervalFromScaled (63620397280352571/125000000000000000:ℚ) (3738980468392,3744225387238)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807)⟩,⟨powerIntervalFromScaled (401913053463878621/1000000000000000000:ℚ) (2650760672823,2655780405309), powerIntervalFromScaled (6782150788068357/15625000000000000:ℚ) (2965131454317,2970272130463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412)⟩,⟨powerIntervalFromScaled (522865731103378621/1000000000000000000:ℚ) (3888671162275,3893908254114), powerIntervalFromScaled (8662396284630857/15625000000000000:ℚ) (4234868697802,4240056737662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1573179391/2141456000:ℚ) (5074018010938,5089689791069), powerIntervalFromScaled (38405957321/51394944000:ℚ) (5268076041467,5283445757937)⟩,⟨powerIntervalFromScaled (467726539750878621/1000000000000000000:ℚ) (3306004458889,3311222641796), powerIntervalFromScaled (489847089672827/976562500000000:ℚ) (3660486370452,3665732001763)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200)⟩,⟨powerIntervalFromScaled (395570787150684417/1000000000000000000:ℚ) (2590051063383,2595041501033), powerIntervalFromScaled (427315094345262577/1000000000000000000:ℚ) (2898278543176,2903397657782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193)⟩,⟨powerIntervalFromScaled (517280422251384417/1000000000000000000:ℚ) (3828312129484,3833553383370), powerIntervalFromScaled (548470982562462577/1000000000000000000:ℚ) (4169132866713,4174333426718)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38405957321/51394944000:ℚ) (5268076041467,5283445757937), powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186)⟩,⟨powerIntervalFromScaled (459670228152084417/1000000000000000000:ℚ) (3223385898246,3228590102354), powerIntervalFromScaled (493254788838562577/1000000000000000000:ℚ) (3572080386707,3577323945769)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352)⟩,⟨powerIntervalFromScaled (36969931643271873/100000000000000000:ℚ) (2347033361792,2351885717007), powerIntervalFromScaled (42957759588603903/100000000000000000:ℚ) (2920658101460,2925784676229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970)⟩,⟨powerIntervalFromScaled (49279081177091873/100000000000000000:ℚ) (3567187110813,3572430464818), powerIntervalFromScaled (55150991621463903/100000000000000000:ℚ) (4202823436532,4208017762787)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19527804629/25697472000:ℚ) (5466113481111,5481141496186), powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436)⟩,⟨powerIntervalFromScaled (43006670092431873/100000000000000000:ℚ) (2925503178177,2930631335787), powerIntervalFromScaled (49380969660553903/100000000000000000:ℚ) (3577935412271,3583179204144)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (78162896993669511/250000000000000000:ℚ) (1838631602340,1843073892875), powerIntervalFromScaled (426347421961515623/1000000000000000000:ℚ) (2888723291855,2893839146319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (109492709689319511/250000000000000000:ℚ) (3004149489199,3009301753487), powerIntervalFromScaled (549700156286515623/1000000000000000000:ℚ) (4182749632971,4187947719998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10088728283/12848736000:ℚ) (5874179902866,5888402425436), powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365)⟩,⟨powerIntervalFromScaled (91081414467419511/250000000000000000:ℚ) (2297506614960,2302326543060), powerIntervalFromScaled (486857684248315623/1000000000000000000:ℚ) (3504799913786,3510039810473)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (200999972523012769/500000000000000000:ℚ) (2651595476043,2656615597434)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (263827746203062769/500000000000000000:ℚ) (3940668049093,3945900484418)⟩⟩,
    ⟨⟨powerIntervalFromScaled (536919011/642436800:ℚ) (6738642504432,6750743909365), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226912874778512769/500000000000000000:ℚ) (3163861801667,3169054068362)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2813698727567/10000000000000:ℚ) (1576907344776,1581063190974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (239102922067/500000000000:ℚ) (3414446432216,3419678508476)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (595210668134115623/1000000000000000000:ℚ) (4696568038514,4701628394021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (489289889675715623/1000000000000000000:ℚ) (3530332960427,3535574461794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3983898929/3212184000:ℚ) (16024419112133,16058958441340), powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355)⟩,⟨powerIntervalFromScaled (343133026757878621/1000000000000000000:ℚ) (2105450090307,2110129561492), powerIntervalFromScaled (727018706670415623/1000000000000000000:ℚ) (6285276559920,6289436851641)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992), powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668)⟩,⟨powerIntervalFromScaled (91903918557498619/200000000000000000:ℚ) (3221847364805,3227051280213), powerIntervalFromScaled (81444076505190071/125000000000000000:ℚ) (5357903896483,5362670047183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408), powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125)⟩,⟨powerIntervalFromScaled (70868145558858619/200000000000000000:ℚ) (2206364547406,2211120797951), powerIntervalFromScaled (69021582598402571/125000000000000000:ℚ) (4210182112475,4215375025854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (574496653/428291200:ℚ) (19025272689409,19081230321355), powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722)⟩,⟨powerIntervalFromScaled (118072950267018619/200000000000000000:ℚ) (4640974640267,4646053926471), powerIntervalFromScaled (101490107355865071/125000000000000000:ℚ) (7382369068449,7385562233667)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520)⟩,⟨powerIntervalFromScaled (561719059673318721/1000000000000000000:ℚ) (4316625256451,4321795699040), powerIntervalFromScaled (166884981913562687/250000000000000000:ℚ) (5550471431668,5555129376624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361)⟩,⟨powerIntervalFromScaled (463069418340918721/1000000000000000000:ℚ) (3258165098448,3263375550495), powerIntervalFromScaled (142939530934587687/250000000000000000:ℚ) (4429456087106,4434598629486)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17884551527/12848736000:ℚ) (20631112630003,20699450971722), powerIntervalFromScaled (12139584997/8565824000:ℚ) (21460605866083,21535567741530)⟩,⟨powerIntervalFromScaled (720860090353318721/1000000000000000000:ℚ) (6207872012627,6212090755329), powerIntervalFromScaled (210728241313812687/250000000000000000:ℚ) (7796390280960,7799156104317)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (149308595063191113/250000000000000000:ℚ) (4719845841985,4724897991865), powerIntervalFromScaled (14149639622835247/20000000000000000:ℚ) (6040769585364,6045109804556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (125543127064191113/250000000000000000:ℚ) (3666537230212,3671782891267), powerIntervalFromScaled (12310369469691247/20000000000000000:ℚ) (4931785138318,4936755153547)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12139584997/8565824000:ℚ) (21460605866083,21535567741530), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (192808927535091113/250000000000000000:ℚ) (6849745005609,6853439023754), powerIntervalFromScaled (17966919283183247/20000000000000000:ℚ) (8554310313694,8556213851052)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883)⟩,⟨powerIntervalFromScaled (324698477572309183/500000000000000000:ℚ) (5332102496922,5336882404548), powerIntervalFromScaled (710458162707596209/1000000000000000000:ℚ) (6077820546142,6082134392416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (56261322301/41115955200:ℚ) (19873621602954,19936045310119)⟩,⟨powerIntervalFromScaled (279069922178309183/500000000000000000:ℚ) (4276619122034,4281798453775), powerIntervalFromScaled (620486739831196209/1000000000000000000:ℚ) (4989876683992,4994821897195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (24928821931/17131648000:ℚ) (22738233518928,22823684141078)⟩,⟨powerIntervalFromScaled (419368161617509183/500000000000000000:ℚ) (7740182993134,7743008706071), powerIntervalFromScaled (909250622927096209/1000000000000000000:ℚ) (8705980187920,8707699409458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036)⟩,⟨powerIntervalFromScaled (333360427834997831/500000000000000000:ℚ) (5540553992211,5545217745138), powerIntervalFromScaled (145812528076620161/200000000000000000:ℚ) (6311032102948,6315172643951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56261322301/41115955200:ℚ) (19873621602954,19936045310119), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014)⟩,⟨powerIntervalFromScaled (288723926889347831/500000000000000000:ℚ) (4493807799641,4498932589160), powerIntervalFromScaled (128227758736180161/200000000000000000:ℚ) (5233621483201,5238452257419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24928821931/17131648000:ℚ) (22738233518928,22823684141078), powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038)⟩,⟨powerIntervalFromScaled (431954522688047831/500000000000000000:ℚ) (8080867489546,8083321436636), powerIntervalFromScaled (187181189516660161/200000000000000000:ℚ) (9080217026403,9081465506203)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123)⟩,⟨powerIntervalFromScaled (136747092511408423/200000000000000000:ℚ) (5747706012603,5752243267316), powerIntervalFromScaled (747363300202942527/1000000000000000000:ℚ) (6543102389999,6547058290050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20628457392128,20696774774909)⟩,⟨powerIntervalFromScaled (119300248496648423/200000000000000000:ℚ) (4711408737744,4716463880713), powerIntervalFromScaled (661542669581542527/1000000000000000000:ℚ) (5477984661924,5482684472730)⟩⟩,
    ⟨⟨powerIntervalFromScaled (443741869/302323200:ℚ) (23173042707966,23262139262038), powerIntervalFromScaled (76085769667/51394944000:ℚ) (23612330850376,23705149043019)⟩,⟨powerIntervalFromScaled (177778536932508423/200000000000000000:ℚ) (8423505479884,8425564905684), powerIntervalFromScaled (962380096392542527/1000000000000000000:ℚ) (9456759733065,9457512413450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312)⟩,⟨powerIntervalFromScaled (700437742872994803/1000000000000000000:ℚ) (5953358336764,5957759489565), powerIntervalFromScaled (7653568410300357/10000000000000000:ℚ) (6773822573997,6777583287253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20628457392128,20696774774909), powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755)⟩,⟨powerIntervalFromScaled (615297116465794803/1000000000000000000:ℚ) (4929201883437,4934172979030), powerIntervalFromScaled (6816952135743357/10000000000000000:ℚ) (5722740525437,5727293596595)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76085769667/51394944000:ℚ) (23612330850376,23705149043019), powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110)⟩,⟨powerIntervalFromScaled (913684462290594803/1000000000000000000:ℚ) (8767887707924,8769530612295), powerIntervalFromScaled (9886700382098357/10000000000000000:ℚ) (9835393179816,9835625790940)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525)⟩,⟨powerIntervalFromScaled (358412370559263413/500000000000000000:ℚ) (6157317085730,6161573263481), powerIntervalFromScaled (195760011828135317/250000000000000000:ℚ) (7002989986884,7006545748854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162)⟩,⟨powerIntervalFromScaled (316916328945863413/500000000000000000:ℚ) (5146975022956,5151848370098), powerIntervalFromScaled (175398338994060317/250000000000000000:ℚ) (5967670820914,5972062121019)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6394618467/4282912000:ℚ) (24056105249580,24152721302110), powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180)⟩,⟨powerIntervalFromScaled (469140837387563413/500000000000000000:ℚ) (9113810790239,9115015926088), powerIntervalFromScaled (253693206319510317/250000000000000000:ℚ) (10215596974329,10215907915925)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525), powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742)⟩,⟨powerIntervalFromScaled (92898498572264939/125000000000000000:ℚ) (6489924322656,6493923582860), powerIntervalFromScaled (390901724800400169/500000000000000000:ℚ) (6986886575842,6990457092461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162), powerIntervalFromScaled (584345504443/411159552000:ℚ) (21593543577886,21669580837868)⟩,⟨powerIntervalFromScaled (82799941808739939/125000000000000000:ℚ) (5488322988483,5493016911327), powerIntervalFromScaled (350742623206700169/500000000000000000:ℚ) (5966331407045,5970723631276)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77385073541/51394944000:ℚ) (24504373158658,24604863804180), powerIntervalFromScaled (51806599673/34263296000:ℚ) (24730194432413,24832651308499)⟩,⟨powerIntervalFromScaled (121622012917127439/125000000000000000:ℚ) (9608804927741,9609351312069), powerIntervalFromScaled (508896146738250169/500000000000000000:ℚ) (10259840131907,10260215691168)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3085125576842,3101661028552), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (99015454071/68526592000:ℚ) (22390202978115,22472762869742), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870)⟩,⟨powerIntervalFromScaled (751264671971813803/1000000000000000000:ℚ) (6592914238631,6596828965023), powerIntervalFromScaled (395143047906052251/500000000000000000:ℚ) (7097583724183,7101051754868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584345504443/411159552000:ℚ) (21593543577886,21669580837868), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063)⟩,⟨powerIntervalFromScaled (671598731948913803/1000000000000000000:ℚ) (5599697948211,5604326691927), powerIntervalFromScaled (355555209065702251/500000000000000000:ℚ) (6085950061171,6090258077754)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51806599673/34263296000:ℚ) (24730194432413,24832651308499), powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681)⟩,⟨powerIntervalFromScaled (985263817401613803/1000000000000000000:ℚ) (9786073782601,9786375328290), powerIntervalFromScaled (515280949996602251/500000000000000000:ℚ) (10447607470803,10448260286414)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175)⟩,⟨powerIntervalFromScaled (379630584518545199/500000000000000000:ℚ) (6695380976000,6699209324739), powerIntervalFromScaled (31947566859939339/40000000000000000:ℚ) (7207778760274,7211142328658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063), powerIntervalFromScaled (196391633439/137053184000:ℚ) (21986299398999,22065535732771)⟩,⟨powerIntervalFromScaled (340365782596445199/500000000000000000:ℚ) (5710960702797,5715521183041), powerIntervalFromScaled (28826802982323339/40000000000000000:ℚ) (6205488585348,6209709106141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39017362739/25697472000:ℚ) (24957141781122,25061584261681), powerIntervalFromScaled (156719102893/102789888000:ℚ) (25185216097602,25291663619722)⟩,⟨powerIntervalFromScaled (498750839828395199/500000000000000000:ℚ) (9963629707717,9963681437794), powerIntervalFromScaled (41731314530127339/40000000000000000:ℚ) (10635714058955,10636649467672)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050)⟩,⟨powerIntervalFromScaled (767177134371795751/1000000000000000000:ℚ) (6797302323307,6801042539218), powerIntervalFromScaled (807012306069746993/1000000000000000000:ℚ) (7317448611403,7320705834077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196391633439/137053184000:ℚ) (21986299398999,22065535732771), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366)⟩,⟨powerIntervalFromScaled (689797705513895751/1000000000000000000:ℚ) (5822087213985,5826576433023), powerIntervalFromScaled (730163862901346993/1000000000000000000:ℚ) (6324922251762,6329052078903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (156719102893/102789888000:ℚ) (25185216097602,25291663619722), powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439)⟩,⟨powerIntervalFromScaled (1009689375374195751/1000000000000000000:ℚ) (10141246184666,10141449153374), powerIntervalFromScaled (1055954845408646993/1000000000000000000:ℚ) (10824135805469,10825359047411)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026)⟩,⟨powerIntervalFromScaled (155002445324859779/200000000000000000:ℚ) (6898656401190,6902306817085), powerIntervalFromScaled (815255133285186741/1000000000000000000:ℚ) (7426570533407,7429719619271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366), powerIntervalFromScaled (594004296191/411159552000:ℚ) (22382905036165,22465404576593)⟩,⟨powerIntervalFromScaled (139759365640259779/200000000000000000:ℚ) (5933053822640,5937468868957), powerIntervalFromScaled (739591434641886741/1000000000000000000:ℚ) (6444226704169,6448262729709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5245625161/3426329600:ℚ) (25414418271664,25522890335439), powerIntervalFromScaled (158018406767/102789888000:ℚ) (25644749190137,25755265358497)⟩,⟨powerIntervalFromScaled (204365318750539779/200000000000000000:ℚ) (10319046406261,10319508863341), powerIntervalFromScaled (1068577512832286741/1000000000000000000:ℚ) (11012848908475,11014365127312)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781)⟩,⟨powerIntervalFromScaled (391383054198629513/500000000000000000:ℚ) (6999421655828,7002980691809), powerIntervalFromScaled (4117086455744059/5000000000000000:ℚ) (7535122104310,7538161353914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594004296191/411159552000:ℚ) (22382905036165,22465404576593), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587)⟩,⟨powerIntervalFromScaled (353864306213079513/500000000000000000:ℚ) (6043837238009,6048175285901), powerIntervalFromScaled (3744762227147059/5000000000000000:ℚ) (6563377947619,6567317153148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (158018406767/102789888000:ℚ) (25644749190137,25755265358497), powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428)⟩,⟨powerIntervalFromScaled (516956513911679513/500000000000000000:ℚ) (10497059225592,10497785867297), powerIntervalFromScaled (5405752680067559/5000000000000000:ℚ) (11201829847765,11203644090912)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161)⟩,⟨powerIntervalFromScaled (395219223077344463/500000000000000000:ℚ) (7099576852688,7103043015448), powerIntervalFromScaled (415749210905147427/500000000000000000:ℚ) (7643081218284,7646009023156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22783366465363,22869193764891)⟩,⟨powerIntervalFromScaled (358296370574344463/500000000000000000:ℚ) (6154414527540,6158672836691), powerIntervalFromScaled (379123277491647427/500000000000000000:ℚ) (6682352338733,6686191794991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9916753669/6424368000:ℚ) (25876209736890,25988789635428), powerIntervalFromScaled (53105903547/34263296000:ℚ) (26108800792851,26223464109655)⟩,⟨powerIntervalFromScaled (522974187178844463/500000000000000000:ℚ) (10675262044081,10676257473574), powerIntervalFromScaled (546836794729847427/500000000000000000:ℚ) (11391055377770,11393172596600)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184)⟩,⟨powerIntervalFromScaled (798028910132437611/1000000000000000000:ℚ) (7199101070565,7202472952670), powerIntervalFromScaled (839498171466924853/1000000000000000000:ℚ) (7750426079850,7753240921815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22783366465363,22869193764891), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475)⟩,⟨powerIntervalFromScaled (725388901029637611/1000000000000000000:ℚ) (6264763107249,6268939022299), powerIntervalFromScaled (767473426996024853/1000000000000000000:ℚ) (6801126576473,6804863442944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (53105903547/34263296000:ℚ) (26108800792851,26223464109655), powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517)⟩,⟨powerIntervalFromScaled (1057932333778437611/1000000000000000000:ℚ) (10853632534611,10854901262220), powerIntervalFromScaled (1106146351600224853/1000000000000000000:ℚ) (11580502520843,11582927570898)⟩⟩])

private theorem secondRRLRLLLChecked : secondRRLRLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054)⟩,⟨powerIntervalFromScaled (201384293562848589/250000000000000000:ℚ) (7297973695897,7301249975063), powerIntervalFromScaled (423708095134971373/500000000000000000:ℚ) (7857135198355,7859835648842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756)⟩,⟨powerIntervalFromScaled (183529195585998589/250000000000000000:ℚ) (6374860732571,6378951682668), powerIntervalFromScaled (388316364520071373/500000000000000000:ℚ) (6919677693374,6923309217868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79983681289/51394944000:ℚ) (26342523236035,26459289721517), powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292)⟩,⟨powerIntervalFromScaled (267466152518748589/250000000000000000:ℚ) (11032148634912,11033695078392), powerIntervalFromScaled (559284252346871373/500000000000000000:ℚ) (11770148560825,11772886202045)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (167/256:ℚ) (3907044096145,3923770048855)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054), powerIntervalFromScaled (204351474499/137053184000:ℚ) (23985022780877,24081027949379)⟩,⟨powerIntervalFromScaled (163757234966174101/200000000000000000:ℚ) (7473470558200,7476572464173), powerIntervalFromScaled (845602719255449667/1000000000000000000:ℚ) (7832655146586,7835382022883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756), powerIntervalFromScaled (241948174763/164463820800:ℚ) (23289374499986,23379452910844)⟩,⟨powerIntervalFromScaled (149719867539014101/200000000000000000:ℚ) (6558871023829,6562813947994), powerIntervalFromScaled (775445215401949667/1000000000000000000:ℚ) (6904271204614,6907916583515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32123402903/20557977600:ℚ) (26577377941559,26696267408292), powerIntervalFromScaled (321883680967/205579776000:ℚ) (26695230165386,26815188571838)⟩,⟨powerIntervalFromScaled (217513633903314101/200000000000000000:ℚ) (11298677675456,11300646419152), powerIntervalFromScaled (1119018781501349667/1000000000000000000:ℚ) (11777040889214,11779789973649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (167/256:ℚ) (3907044096145,3923770048855), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (204351474499/137053184000:ℚ) (23985022780877,24081027949379), powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178)⟩,⟨powerIntervalFromScaled (411254697325661281/500000000000000000:ℚ) (7523023260836,7526074863289), powerIntervalFromScaled (169893750447924899/200000000000000000:ℚ) (7884871612196,7887541990518)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241948174763/164463820800:ℚ) (23289374499986,23379452910844), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614)⟩,⟨powerIntervalFromScaled (376472283281111281/500000000000000000:ℚ) (6614399202634,6618296004273), powerIntervalFromScaled (155988150496644899/200000000000000000:ℚ) (6962651827502,6966244449425)⟩⟩,
    ⟨⟨powerIntervalFromScaled (321883680967/205579776000:ℚ) (26695230165386,26815188571838), powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215)⟩,⟨powerIntervalFromScaled (546765066551111281/500000000000000000:ℚ) (11388882124269,11390995837779), powerIntervalFromScaled (225031270948664899/200000000000000000:ℚ) (11871113518644,11874019365197)⟩⟩]))

private theorem secondRRLRLLRChecked : secondRRLRLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLRLL : SmallRowFastTree := .split secondRRLRLLL secondRRLRLLR

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLLChecked secondRRLRLLRChecked

private def secondRRLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (169/256:ℚ) (4010724458504,4027414775766)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178), powerIntervalFromScaled (205095070541/137053184000:ℚ) (24176573166578,24274226729971)⟩,⟨powerIntervalFromScaled (413105955626371973/500000000000000000:ℚ) (7572402099166,7575403112426), powerIntervalFromScaled (85331413033588327/100000000000000000:ℚ) (7936916860693,7939530436516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614), powerIntervalFromScaled (404856756563/274106368000:ℚ) (23493469800855,23585277262159)⟩,⟨powerIntervalFromScaled (378636291339721973/500000000000000000:ℚ) (6669853067614,6673703146093), powerIntervalFromScaled (78441918355468327/100000000000000000:ℚ) (7020963286586,7024502518386)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13438888871/8565824000:ℚ) (26813365781665,26934398104215), powerIntervalFromScaled (323182984841/205579776000:ℚ) (26931784898983,27053896121730)⟩,⟨powerIntervalFromScaled (549739520659071973/500000000000000000:ℚ) (11479112133811,11481371879787), powerIntervalFromScaled (113128106951178327/100000000000000000:ℚ) (11965221870831,11968285605180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (169/256:ℚ) (4010724458504,4027414775766), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (205095070541/137053184000:ℚ) (24176573166578,24274226729971), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169)⟩,⟨powerIntervalFromScaled (829893685079253307/1000000000000000000:ℚ) (7621604598077,7624554746912), powerIntervalFromScaled (107142351419482803/125000000000000000:ℚ) (7988788326248,7991344805903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (404856756563/274106368000:ℚ) (23493469800855,23585277262159), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414)⟩,⟨powerIntervalFromScaled (761583348506953307/1000000000000000000:ℚ) (6725229952245,6729032717384), powerIntervalFromScaled (98610058572545303/125000000000000000:ℚ) (7079202837289,7082688056628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (323182984841/205579776000:ℚ) (26931784898983,27053896121730), powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504)⟩,⟨powerIntervalFromScaled (1105414858319753307/1000000000000000000:ℚ) (11569365034933,11571771864507), powerIntervalFromScaled (142174110948670303/125000000000000000:ℚ) (12059363206148,12062585942162)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (171/256:ℚ) (4115887723113,4132529454961)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169), powerIntervalFromScaled (205838666583/137053184000:ℚ) (24368951779387,24468267900072)⟩,⟨powerIntervalFromScaled (833554676788302991/1000000000000000000:ℚ) (7670628300446,7673527320016), powerIntervalFromScaled (860942753336913289/1000000000000000000:ℚ) (8040483460962,8042982561594)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414), powerIntervalFromScaled (1219399665563/822319104000:ℚ) (23698533108668,23792086044160)⟩,⟨powerIntervalFromScaled (765876826714002991/1000000000000000000:ℚ) (6780527209243,6784282081290), powerIntervalFromScaled (793324567745713289/1000000000000000000:ℚ) (7137367754132,7140798349451)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9524489317/6046464000:ℚ) (27050487625746,27173682740504), powerIntervalFromScaled (21632152581/13705318400:ℚ) (27169474070186,27293758076471)⟩,⟨powerIntervalFromScaled (1111337548468102991/1000000000000000000:ℚ) (11659638173600,11662193126403), powerIntervalFromScaled (1143491770976813289/1000000000000000000:ℚ) (12153534799977,12156917639733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (171/256:ℚ) (4115887723113,4132529454961), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (205838666583/137053184000:ℚ) (24368951779387,24468267900072), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867)⟩,⟨powerIntervalFromScaled (837194847247408739/1000000000000000000:ℚ) (7719470766985,7722318402795), powerIntervalFromScaled (864725914538970103/1000000000000000000:ℚ) (8091999734724,8094441184240)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1219399665563/822319104000:ℚ) (23698533108668,23792086044160), powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020)⟩,⟨powerIntervalFromScaled (770152980175508739/1000000000000000000:ℚ) (6835742210331,6839448619925), powerIntervalFromScaled (797751441454270103/1000000000000000000:ℚ) (7195455330501,7198830700992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21632152581/13705318400:ℚ) (27169474070186,27293758076471), powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380)⟩,⟨powerIntervalFromScaled (1117247076327308739/1000000000000000000:ℚ) (11749928910719,11752633014899), powerIntervalFromScaled (1149577681890270103/1000000000000000000:ℚ) (12247733942546,12251277976346)⟩⟩]))

private theorem secondRRLRLRLChecked : secondRRLRLRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (173/256:ℚ) (4222537383368,4239117375990)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867), powerIntervalFromScaled (1652658101/1096425472:ℚ) (24562159189006,24663152069634)⟩,⟨powerIntervalFromScaled (84081415753238369/100000000000000000:ℚ) (7768129576106,7770925583962), powerIntervalFromScaled (868488253443232937/1000000000000000000:ℚ) (8143334635081,8145718172109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020), powerIntervalFromScaled (1224229061437/822319104000:ℚ) (23904565153562,23999880038467)⟩,⟨powerIntervalFromScaled (77441177197078369/100000000000000000:ℚ) (6890872346026,6894529734170), powerIntervalFromScaled (802161050326532937/1000000000000000000:ℚ) (7253462878454,7256782434027)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81282985163/51394944000:ℚ) (27288744340359,27414122245380), powerIntervalFromScaled (325781592589/205579776000:ℚ) (27408298544146,27534775362794)⟩,⟨powerIntervalFromScaled (112314340666288369/100000000000000000:ℚ) (11840234621984,11843088894223), powerIntervalFromScaled (1155650582759232937/1000000000000000000:ℚ) (12341957938768,12345664245153)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (173/256:ℚ) (4222537383368,4239117375990), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (1652658101/1096425472:ℚ) (24562159189006,24663152069634), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342)⟩,⟨powerIntervalFromScaled (844412568924906387/1000000000000000000:ℚ) (7816602323785,7819346469738), powerIntervalFromScaled (109028716093646751/125000000000000000:ℚ) (8194485667101,8196811040941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1224229061437/822319104000:ℚ) (23904565153562,23999880038467), powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816)⟩,⟨powerIntervalFromScaled (778653165380506387/1000000000000000000:ℚ) (6945915025422,6949522843448), powerIntervalFromScaled (100819169399571751/125000000000000000:ℚ) (7311387728495,7314650889749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (325781592589/205579776000:ℚ) (27408298544146,27534775362794), powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092)⟩,⟨powerIntervalFromScaled (1129026504438906387/1000000000000000000:ℚ) (11930552697699,11933558143234), powerIntervalFromScaled (145213804528021751/125000000000000000:ℚ) (12436204108082,12440073753852)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (175/256:ℚ) (4330676900127,4347181797384)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342), powerIntervalFromScaled (207325858667/137053184000:ℚ) (24756195963476,24858879846851)⟩,⟨powerIntervalFromScaled (105998755363812963/125000000000000000:ℚ) (7864886623424,7867578683730), powerIntervalFromScaled (875950299372031223/1000000000000000000:ℚ) (8245450353236,8247717323812)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816), powerIntervalFromScaled (409686152437/274106368000:ℚ) (24111566663337,24208660024230)⟩,⟨powerIntervalFromScaled (97859640485637963/125000000000000000:ℚ) (7000867675979,7004425385521), powerIntervalFromScaled (810928317109931223/1000000000000000000:ℚ) (7369227229370,7372433427567)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54405207421/34263296000:ℚ) (27528136789252,27655717544092), powerIntervalFromScaled (327080896463/205579776000:ℚ) (27648259183210,27776948904468)⟩,⟨powerIntervalFromScaled (141862041852000463/125000000000000000:ℚ) (12020880542628,12024038155268), powerIntervalFromScaled (1167757205133731223/1000000000000000000:ℚ) (12530469784290,12534503824517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (175/256:ℚ) (4330676900127,4347181797384), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (207325858667/137053184000:ℚ) (24756195963476,24858879846851), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912)⟩,⟨powerIntervalFromScaled (851546541175982697/1000000000000000000:ℚ) (7912980105721,7915619866787), powerIntervalFromScaled (879649924440778337/1000000000000000000:ℚ) (8296226233198,8298434571012)⟩⟩,
    ⟨⟨powerIntervalFromScaled (409686152437/274106368000:ℚ) (24111566663337,24208660024230), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720)⟩,⟨powerIntervalFromScaled (787083611162082697/1000000000000000000:ℚ) (7055727743320,7059234816278), powerIntervalFromScaled (815285897321578337/1000000000000000000:ℚ) (7426978747876,7430127424904)⟩⟩,
    ⟨⟨powerIntervalFromScaled (327080896463/205579776000:ℚ) (27648259183210,27776948904468), powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932)⟩,⟨powerIntervalFromScaled (1140752863149382697/1000000000000000000:ℚ) (12111215575840,12114526337985), powerIntervalFromScaled (1173790852542778337/1000000000000000000:ℚ) (12624752315406,12628951793455)⟩⟩]))

private theorem secondRRLRLRRChecked : secondRRLRLRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split secondRRLRLRL secondRRLRLRR

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLRLChecked secondRRLRLRRChecked

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (177/256:ℚ) (4440309702386,4456725947302)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912), powerIntervalFromScaled (208069454709/137053184000:ℚ) (24951062669180,25055451838167)⟩,⟨powerIntervalFromScaled (427541012803750381/500000000000000000:ℚ) (7960880418541,7963467676876), powerIntervalFromScaled (883328563295869573/1000000000000000000:ℚ) (8346810863831,8348960349915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720), powerIntervalFromScaled (246777570637/164463820800:ℚ) (24319538363471,24418426778143)⟩,⟨powerIntervalFromScaled (395636295542200381/500000000000000000:ℚ) (7110492691035,7113948609544), powerIntervalFromScaled (819626057293469573/1000000000000000000:ℚ) (7484639668660,7487730277007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (819326371/513949440:ℚ) (27768665833379,27898469558932), powerIntervalFromScaled (109460066779/68526592000:ℚ) (27889356846945,28020279622315)⟩,⟨powerIntervalFromScaled (573298027493300381/500000000000000000:ℚ) (12201555230550,12205020113212), powerIntervalFromScaled (1179811341710669573/1000000000000000000:ℚ) (12719049063519,12723415011062)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (177/256:ℚ) (4440309702386,4456725947302), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (208069454709/137053184000:ℚ) (24951062669180,25055451838167), powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151)⟩,⟨powerIntervalFromScaled (171719291657782051/200000000000000000:ℚ) (8008585226794,8011119788964), powerIntervalFromScaled (443493087743366583/500000000000000000:ℚ) (8397201818987,8399292244854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (246777570637/164463820800:ℚ) (24319538363471,24418426778143), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206)⟩,⟨powerIntervalFromScaled (159088805543602051/200000000000000000:ℚ) (7165160000482,7168564256880), powerIntervalFromScaled (411974379346116583/500000000000000000:ℚ) (7542207394027,7545239396749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (109460066779/68526592000:ℚ) (27889356846945,28020279622315), powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263)⟩,⟨powerIntervalFromScaled (230485175213082051/200000000000000000:ℚ) (12291896953974,12295516916794), powerIntervalFromScaled (592909318048966583/500000000000000000:ℚ) (12813357404624,12817890841660)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (179/256:ℚ) (4551439187929,4567753024152)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151), powerIntervalFromScaled (208813050751/137053184000:ℚ) (25146759870861,25252868648290)⟩,⟨powerIntervalFromScaled (107761225187312889/125000000000000000:ℚ) (8056092212303,8058573894876), powerIntervalFromScaled (890622720769992597/1000000000000000000:ℚ) (8447396689408,8449427857007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206), powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24528480977135,24629181074462)⟩,⟨powerIntervalFromScaled (99949735664962889/125000000000000000:ℚ) (7219727170595,7223079267388), powerIntervalFromScaled (828253963387192597/1000000000000000000:ℚ) (7599679343760,7602652214446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (164514926137/102789888000:ℚ) (28010332330924,28142379209263), powerIntervalFromScaled (329679504211/205579776000:ℚ) (28131592392158,28264768434241)⟩,⟨powerIntervalFromScaled (144780286538975389/125000000000000000:ℚ) (12382238207181,12386014198451), powerIntervalFromScaled (1191812699365092597/1000000000000000000:ℚ) (12907674728497,12912376663368)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (179/256:ℚ) (4551439187929,4567753024152), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (208813050751/137053184000:ℚ) (25146759870861,25252868648290), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902)⟩,⟨powerIntervalFromScaled (173112403541621309/200000000000000000:ℚ) (8103399073692,8105827703194), powerIntervalFromScaled (894238159106634599/1000000000000000000:ℚ) (8497393082602,8499364804267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1238717249059/822319104000:ℚ) (24528480977135,24629181074462), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317)⟩,⟨powerIntervalFromScaled (160746825667101309/200000000000000000:ℚ) (7274191717706,7277491167538), powerIntervalFromScaled (832541633448134599/1000000000000000000:ℚ) (7657052954931,7659966177677)⟩⟩,
    ⟨⟨powerIntervalFromScaled (329679504211/205579776000:ℚ) (28131592392158,28264768434241), powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535)⟩,⟨powerIntervalFromScaled (232809053967561309/200000000000000000:ℚ) (12472576464947,12476509421629), powerIntervalFromScaled (1197793495369934599/1000000000000000000:ℚ) (13001998438541,13006869867951)⟩⟩]))

private theorem secondRRLRRLLChecked : secondRRLRRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (181/256:ℚ) (4664068723965,4680266197203)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902), powerIntervalFromScaled (209556646793/137053184000:ℚ) (25343288131628,25451130880198)⟩,⟨powerIntervalFromScaled (869013069580414893/1000000000000000000:ℚ) (8150503526263,8152878939125), powerIntervalFromScaled (897832450660304853/1000000000000000000:ℚ) (8547188622730,8549100721131)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317), powerIntervalFromScaled (414515548311/274106368000:ℚ) (24738395225212,24840923685023)⟩,⟨powerIntervalFromScaled (807852721398214893/1000000000000000000:ℚ) (7328551175354,7331797500971), powerIntervalFromScaled (836811731142804853/1000000000000000000:ℚ) (7714325681725,7717178751099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27527429679/17131648000:ℚ) (28253137137320,28387447411535), powerIntervalFromScaled (66195761617/41115955200:ℚ) (28374966672912,28510416255248)⟩,⟨powerIntervalFromScaled (1169834774939614893/1000000000000000000:ℚ) (12562909215616,12567000063359), powerIntervalFromScaled (1203760988165304853/1000000000000000000:ℚ) (13096325951650,13101367860681)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (181/256:ℚ) (4664068723965,4680266197203), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (209556646793/137053184000:ℚ) (25343288131628,25451130880198), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284)⟩,⟨powerIntervalFromScaled (872442919967298087/1000000000000000000:ℚ) (8197403301884,8199725344392), powerIntervalFromScaled (180281111159118183/200000000000000000:ℚ) (8596780950502,8598633258597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (414515548311/274106368000:ℚ) (24738395225212,24840923685023), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685)⟩,⟨powerIntervalFromScaled (811953629325698087/1000000000000000000:ℚ) (7382803094114,7385995828333), powerIntervalFromScaled (168212843787138183/200000000000000000:ℚ) (7771494995274,7774287416282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66195761617/41115955200:ℚ) (28374966672912,28510416255248), powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306)⟩,⟨powerIntervalFromScaled (1175610774095698087/1000000000000000000:ℚ) (12653233960961,12657483614127), powerIntervalFromScaled (241943028399558183/200000000000000000:ℚ) (13190654698080,13195868060214)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284), powerIntervalFromScaled (42060048567/27410636800:ℚ) (25540648012970,25650239135158)⟩,⟨powerIntervalFromScaled (875851531907959039/1000000000000000000:ℚ) (8244096148880,8246364677125), powerIntervalFromScaled (904957435075128529/1000000000000000000:ℚ) (8646167723049,8647960084037)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685), powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24949281826314,25053655379258)⟩,⟨powerIntervalFromScaled (816036817119159039/1000000000000000000:ℚ) (7436945041425,7440083727096), powerIntervalFromScaled (845299059485128529/1000000000000000000:ℚ) (7828558383477,7831289671533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (165814230011/102789888000:ℚ) (28497081105267,28633675079306), powerIntervalFromScaled (110759370653/68526592000:ℚ) (28619480540550,28757223997457)⟩,⟨powerIntervalFromScaled (1181373233964859039/1000000000000000000:ℚ) (12743548216052,12747957577730), powerIntervalFromScaled (1215655921305028529/1000000000000000000:ℚ) (13284982121311,13290367898445)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (183/256:ℚ) (4778201647734,4794268607169), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (42060048567/27410636800:ℚ) (25540648012970,25650239135158), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710)⟩,⟨powerIntervalFromScaled (4396194343131519/5000000000000000:ℚ) (8290579831908,8292794711735), powerIntervalFromScaled (454244024628842277/500000000000000000:ℚ) (8695346613824,8697078881091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1248376040807/822319104000:ℚ) (24949281826314,25053655379258), powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547)⟩,⟨powerIntervalFromScaled (4100511249803519/5000000000000000:ℚ) (7490974601415,7494058791391), powerIntervalFromScaled (424758107820692277/500000000000000000:ℚ) (7885513350833,7888183031729)⟩⟩,
    ⟨⟨powerIntervalFromScaled (110759370653/68526592000:ℚ) (28619480540550,28757223997457), powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268)⟩,⟨powerIntervalFromScaled (5935610606921519/5000000000000000:ℚ) (12833849509118,12838419471148), powerIntervalFromScaled (610791645356742277/500000000000000000:ℚ) (13379305677909,13384864820374)⟩⟩]))

private theorem secondRRLRRLRChecked : secondRRLRRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false) true)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split secondRRLRRLL secondRRLRRLR

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRRLLChecked secondRRLRRLRChecked

private def secondRRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710), powerIntervalFromScaled (211043838877/137053184000:ℚ) (25738840074762,25850194012729)⟩,⟨powerIntervalFromScaled (35304195741206001/40000000000000000:ℚ) (8336852131869,8339013238828), powerIntervalFromScaled (911997359297165429/1000000000000000000:ℚ) (8744315312504,8745987349577)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547), powerIntervalFromScaled (1253205436681/822319104000:ℚ) (25161141496792,25267376924212)⟩,⟨powerIntervalFromScaled (32965995728470001/40000000000000000:ℚ) (7544889374738,7547918631839), powerIntervalFromScaled (853715650445465429/1000000000000000000:ℚ) (7942357418296,7944965028162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41615970487/25697472000:ℚ) (28742165084754,28881063123268), powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130)⟩,⟨powerIntervalFromScaled (47714296134702001/40000000000000000:ℚ) (12924135381417,12928866824410), powerIntervalFromScaled (1227497215037265429/1000000000000000000:ℚ) (13473622837413,13479356283995)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (185/256:ℚ) (4893841267106,4909763366775), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (211043838877/137053184000:ℚ) (25738840074762,25850194012729), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893)⟩,⟨powerIntervalFromScaled (110743696276032353/125000000000000000:ℚ) (8382910845786,8385018065079), powerIntervalFromScaled (457742663169511743/500000000000000000:ℚ) (8793071524866,8794683205363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1253205436681/822319104000:ℚ) (25161141496792,25267376924212), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762)⟩,⟨powerIntervalFromScaled (103522464051407353/125000000000000000:ℚ) (7598686978412,7601660875391), powerIntervalFromScaled (428948663562961743/500000000000000000:ℚ) (7999088123093,8001633208371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (333577415833/205579776000:ℚ) (28865134843710,29005192570130), powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259)⟩,⟨powerIntervalFromScaled (149822380887882353/125000000000000000:ℚ) (13014403387113,13019297180471), powerIntervalFromScaled (616698829637811743/500000000000000000:ℚ) (13567931082198,13573839760156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893), powerIntervalFromScaled (12458084407/8061952000:ℚ) (25937864875280,26050996110778)⟩,⟨powerIntervalFromScaled (889272862429294303/1000000000000000000:ℚ) (8428753786708,8430807013138), powerIntervalFromScaled (918951911719690953/1000000000000000000:ℚ) (8841612972707,8843164180284)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762), powerIntervalFromScaled (83868988837/54821273600:ℚ) (25373974950759,25482089084561)⟩,⟨powerIntervalFromScaled (832191673273694303/1000000000000000000:ℚ) (7652365045662,7655283165168), powerIntervalFromScaled (862061209097990953/1000000000000000000:ℚ) (8055703018587,8058185135991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11140902259/6852659200:ℚ) (28988389923076,29129612451259), powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691)⟩,⟨powerIntervalFromScaled (1204287019951894303/1000000000000000000:ℚ) (13104651093144,13109708095081), powerIntervalFromScaled (1239284588610990953/1000000000000000000:ℚ) (13662227907355,13668312732437)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (187/256:ℚ) (5010990861153,5026753561313), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (12458084407/8061952000:ℚ) (25937864875280,26050996110778), powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855)⟩,⟨powerIntervalFromScaled (111571841767471023/125000000000000000:ℚ) (8474378783612,8476377921534), powerIntervalFromScaled (922397076964137343/1000000000000000000:ℚ) (8889937393731,8891428022035)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83868988837/54821273600:ℚ) (25373974950759,25482089084561), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825)⟩,⟨powerIntervalFromScaled (104523217710958523/125000000000000000:ℚ) (7705921225767,7708783160314), powerIntervalFromScaled (866207259961137343/1000000000000000000:ℚ) (8112199674117,8114618390605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19698630571/12092928000:ℚ) (29111930428348,29254322879691), powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288)⟩,⟨powerIntervalFromScaled (151247661180821023/125000000000000000:ℚ) (13194876079108,13200097136671), powerIntervalFromScaled (1245157968407437343/1000000000000000000:ℚ) (13756510820571,13762772697037)⟩⟩]))

private theorem secondRRLRRRLChecked : secondRRLRRRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855), powerIntervalFromScaled (212531030961/137053184000:ℚ) (26137722971206,26252646025490)⟩,⟨powerIntervalFromScaled (223963787365430683/250000000000000000:ℚ) (8519783681291,8521728644556), powerIntervalFromScaled (925820783783726843/1000000000000000000:ℚ) (8938042541456,8939472494071)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825), powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25587782900101,25697792622625)⟩,⟨powerIntervalFromScaled (210040470928330683/250000000000000000:ℚ) (7759353183899,7762158535827), powerIntervalFromScaled (870335443497226843/1000000000000000000:ℚ) (8168575674851,8170930567588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (83881592911/51394944000:ℚ) (29235756464853,29379323968288), powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739)⟩,⟨powerIntervalFromScaled (303915455822105683/250000000000000000:ℚ) (13285075937128,13290461886219), powerIntervalFromScaled (1251017764208626843/1000000000000000000:ℚ) (13850777342009,13857217162650)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (189/256:ℚ) (5129653680708,5145242249172), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (212531030961/137053184000:ℚ) (26137722971206,26252646025490), powerIntervalFromScaled (106451414491/68526592000:ℚ) (26237964678479,26353789099944)⟩,⟨powerIntervalFromScaled (112389259086511287/125000000000000000:ℚ) (8564966340276,8566857052182), powerIntervalFromScaled (232305748518659887/250000000000000000:ℚ) (8985926185117,8987295375517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1262864228429/822319104000:ℚ) (25587782900101,25697792622625), powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886)⟩,⟨powerIntervalFromScaled (105515008197698787/125000000000000000:ℚ) (7812658600990,7815406982431), powerIntervalFromScaled (218611430917209887/250000000000000000:ℚ) (8224828621641,8227119277965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (112058674527/68526592000:ℚ) (29359868137755,29504615829739), powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556)⟩,⟨powerIntervalFromScaled (152666073668373787/125000000000000000:ℚ) (13375248271750,13380799937148), powerIntervalFromScaled (314215985433959887/250000000000000000:ℚ) (13945025004192,13951643650348)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359)⟩ ![
    ⟨⟨powerIntervalFromScaled (106451414491/68526592000:ℚ) (26237964678479,26353789099944), powerIntervalFromScaled (213274627003/137053184000:ℚ) (26338414917644,26455144351376)⟩,⟨powerIntervalFromScaled (902351468300137929/1000000000000000000:ℚ) (8609924636726,8611761029967), powerIntervalFromScaled (233150917479063597/250000000000000000:ℚ) (9033586109578,9034894461073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (210879821061/137053184000:ℚ) (25695052532397,25806016395886), powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25802566054494,25914488298389)⟩,⟨powerIntervalFromScaled (848060253691937929/1000000000000000000:ℚ) (7865835173576,7868526206420), powerIntervalFromScaled (219634516154388597/250000000000000000:ℚ) (8280956130885,8283182148274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (168412837759/102789888000:ℚ) (29484265552051,29630198576556), powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078)⟩,⟨powerIntervalFromScaled (1226981555657337929/1000000000000000000:ℚ) (13465390699818,13471108895194), powerIntervalFromScaled (315674116721613597/250000000000000000:ℚ) (14039251351889,14046049693470)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (191/256:ℚ) (5249832948906,5265232462359), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (213274627003/137053184000:ℚ) (26338414917644,26455144351376), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (226391825231390771/250000000000000000:ℚ) (8654656462338,8656438478949), powerIntervalFromScaled (467981386784359643/500000000000000000:ℚ) (9081020115233,9082267560919)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1267693624303/822319104000:ℚ) (25802566054494,25914488298389), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (212995603652640771/250000000000000000:ℚ) (7918880613658,7921513929513), powerIntervalFromScaled (441306215330759643/500000000000000000:ℚ) (8336955834379,8339116820415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67495065491/41115955200:ℚ) (29608948812576,29756072321078), powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471)⟩,⟨powerIntervalFromScaled (308155172604690771/250000000000000000:ℚ) (13555500850355,13561386378304), powerIntervalFromScaled (634257652865959643/500000000000000000:ℚ) (14133453942002,14140432837507)⟩⟩]))

private theorem secondRRLRRRRChecked : secondRRLRRRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split secondRRLRRRL secondRRLRRRR

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRRLChecked secondRRLRRRRChecked

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (42803644609/27410636800:ℚ) (26539941268126,26658491681286)⟩,⟨powerIntervalFromScaled (227190383844466481/250000000000000000:ℚ) (8699159724266,8700887315571), powerIntervalFromScaled (117412533433996549/125000000000000000:ℚ) (9128226017926,9129412500631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (424174340059/274106368000:ℚ) (26018325121420,26132176869514)⟩,⟨powerIntervalFromScaled (213971628767291481/250000000000000000:ℚ) (7971792648566,7974367888727), powerIntervalFromScaled (110833598286846549/125000000000000000:ℚ) (8392825379195,8394920951528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1761067601/1070728000:ℚ) (29733918023998,29882237175471), powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727)⟩,⟨powerIntervalFromScaled (309561490498291481/250000000000000000:ℚ) (13645576364461,13651630016516), powerIntervalFromScaled (159290053064509049/125000000000000000:ℚ) (14227630343455,14234790639992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (193/256:ℚ) (5371531861711,5386727207004), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (42803644609/27410636800:ℚ) (26539941268126,26658491681286), powerIntervalFromScaled (107195010533/68526592000:ℚ) (26641017517435,26760483907564)⟩,⟨powerIntervalFromScaled (911934136633481173/1000000000000000000:ℚ) (8743432345016,8745105471577), powerIntervalFromScaled (942616114243112241/1000000000000000000:ℚ) (9175201648851,9176327121089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (424174340059/274106368000:ℚ) (26018325121420,26132176869514), powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976)⟩,⟨powerIntervalFromScaled (859772521962881173/1000000000000000000:ℚ) (8024569020820,8027085836228), powerIntervalFromScaled (890707096184312241/1000000000000000000:ℚ) (8448562427530,8450592213847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (338774631329/205579776000:ℚ) (29859173290827,30008693251727), powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669)⟩,⟨powerIntervalFromScaled (1243857338903581173/1000000000000000000:ℚ) (13735614895200,13741837451856), powerIntervalFromScaled (1280111789653612241/1000000000000000000:ℚ) (14321778137089,14329120670398)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845)⟩ ![
    ⟨⟨powerIntervalFromScaled (107195010533/68526592000:ℚ) (26641017517435,26760483907564), powerIntervalFromScaled (214761819087/137053184000:ℚ) (26742302574623,26862688606419)⟩,⟨powerIntervalFromScaled (183017013967032639/200000000000000000:ℚ) (8787472262375,8789090893939), powerIntervalFromScaled (37836411067021781/40000000000000000:ℚ) (9221944854482,9223009278396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (637468859057/411159552000:ℚ) (26126570842574,26241393726976), powerIntervalFromScaled (1277352416051/822319104000:ℚ) (26235060806180,26350859091358)⟩,⟨powerIntervalFromScaled (172728080469812639/200000000000000000:ℚ) (8077207488002,8079665539212), powerIntervalFromScaled (35789093006777781/40000000000000000:ℚ) (8504164656595,8506128294581)⟩⟩,
    ⟨⟨powerIntervalFromScaled (169712141633/102789888000:ℚ) (29984714717405,30135440661669), powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946)⟩,⟨powerIntervalFromScaled (249890957966432639/200000000000000000:ℚ) (13825614107491,13832006338225), powerIntervalFromScaled (51435574709129781/40000000000000000:ℚ) (14415894915557,14423420510026)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (195/256:ℚ) (5494753588423,5509729463845), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (214761819087/137053184000:ℚ) (26742302574623,26862688606419), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495)⟩,⟨powerIntervalFromScaled (918214300289743383/1000000000000000000:ℚ) (8831277429316,8832841544760), powerIntervalFromScaled (949182717736626713/1000000000000000000:ℚ) (9268453496477,9269456843789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1277352416051/822319104000:ℚ) (26235060806180,26350859091358), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721)⟩,⟨powerIntervalFromScaled (867490123445443383/1000000000000000000:ℚ) (8129705822622,8132104779763), powerIntervalFromScaled (898729438259226713/1000000000000000000:ℚ) (8559629758473,8561526895778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (113357978401/68526592000:ℚ) (30110542407916,30262479516946), powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037)⟩,⟨powerIntervalFromScaled (1255038283619043383/1000000000000000000:ℚ) (13915571678000,13922134341298), powerIntervalFromScaled (1291653125490826713/1000000000000000000:ℚ) (14509978283211,14517687751899)⟩⟩]))

private theorem secondRRRLLLLChecked : secondRRRLLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495), powerIntervalFromScaled (215505415129/137053184000:ℚ) (26945499387555,27067735716333)⟩,⟨powerIntervalFromScaled (460660896733332081/500000000000000000:ℚ) (8874845813917,8876355401195), powerIntervalFromScaled (952433400566214823/1000000000000000000:ℚ) (9314725451602,9315667703557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721), powerIntervalFromScaled (3016898381/1934868480:ℚ) (26452773811910,26570535716986)⟩,⟨powerIntervalFromScaled (435660826314232081/500000000000000000:ℚ) (8182061811991,8184401354731), powerIntervalFromScaled (902713400631514823/1000000000000000000:ℚ) (8614955440003,8616785734204)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17036179357/10278988800:ℚ) (30236656466380,30389809929037), powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250)⟩,⟨powerIntervalFromScaled (630303894630132081/500000000000000000:ℚ) (14005485295037,14012219138412), powerIntervalFromScaled (1297403029857914823/1000000000000000000:ℚ) (14604025856008,14611920000664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (197/256:ℚ) (5619501272177,5634242188702), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (215505415129/137053184000:ℚ) (26945499387555,27067735716333), powerIntervalFromScaled (4317544263/2741063680:ℚ) (27047411280518,27170578274374)⟩,⟨powerIntervalFromScaled (924407514996625761/1000000000000000000:ℚ) (8918175399279,8919630455371), powerIntervalFromScaled (955662288475271887/1000000000000000000:ℚ) (9360758611650,9361639758970)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3016898381/1934868480:ℚ) (26452773811910,26570535716986), powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931)⟩,⟨powerIntervalFromScaled (875134957432125761/1000000000000000000:ℚ) (8234273258101,8236553075609), powerIntervalFromScaled (906679177630971887/1000000000000000000:ℚ) (8670139422656,8671902541224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (341373239077/205579776000:ℚ) (30363056996659,30517432009250), powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726)⟩,⟨powerIntervalFromScaled (1266163275907025761/1000000000000000000:ℚ) (14095352658462,14102258418477), powerIntervalFromScaled (1303139047910471887/1000000000000000000:ℚ) (14698035261411,14706114872497)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (4317544263/2741063680:ℚ) (27047411280518,27170578274374), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315)⟩,⟨powerIntervalFromScaled (115037676113299653/125000000000000000:ℚ) (8860532174651,8862059709862), powerIntervalFromScaled (484598080689775439/500000000000000000:ℚ) (9554478236734,9555098727848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (642298254931/411159552000:ℚ) (26561997029281,26680747165931), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266)⟩,⟨powerIntervalFromScaled (108969997972837153/125000000000000000:ℚ) (8188058107538,8190390815097), powerIntervalFromScaled (460848832737325439/500000000000000000:ℚ) (8880120255316,8881623220664)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57003815169/34263296000:ℚ) (30489744102452,30645345868726), powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173)⟩,⟨powerIntervalFromScaled (158066836387474653/125000000000000000:ℚ) (14068989532439,14075844774546), powerIntervalFromScaled (660855460982675439/500000000000000000:ℚ) (15003704933768,15012393499114)⟩⟩])

private theorem secondRRRLLLRChecked : secondRRRLLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRRLLL : SmallRowFastTree := .split secondRRRLLLL secondRRRLLLR

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLLChecked secondRRRLLLRChecked

private def secondRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315), powerIntervalFromScaled (108682202617/68526592000:ℚ) (27457150358780,27584076903818)⟩,⟨powerIntervalFromScaled (92627806832008843/100000000000000000:ℚ) (8944473823298,8945895636082), powerIntervalFromScaled (975587224637804101/1000000000000000000:ℚ) (9646389248159,9646884107962)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266), powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136)⟩,⟨powerIntervalFromScaled (87920956315818843/100000000000000000:ℚ) (8290177328137,8292392674103), powerIntervalFromScaled (929587806169604101/1000000000000000000:ℚ) (8991065409960,8992428057300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42915274361/25697472000:ℚ) (30743978454583,30902049369173), powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120)⟩,⟨powerIntervalFromScaled (127548967560148843/100000000000000000:ℚ) (14246622730354,14253819717896), powerIntervalFromScaled (1333171665868004101/1000000000000000000:ℚ) (15193312571397,15202383358884)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (108682202617/68526592000:ℚ) (27457150358780,27584076903818), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778)⟩,⟨powerIntervalFromScaled (116520867011856523/125000000000000000:ℚ) (9027424700804,9028740937647), powerIntervalFromScaled (39275622289175907/40000000000000000:ℚ) (9737308298476,9737677656780)⟩⟩,
    ⟨⟨powerIntervalFromScaled (43141843387/27410636800:ℚ) (27001336700456,27124082719136), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715)⟩,⟨powerIntervalFromScaled (110823196282806523/125000000000000000:ℚ) (8391678042102,8393774963106), powerIntervalFromScaled (37496187792923907/40000000000000000:ℚ) (9101405403561,9102626565868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (172310749381/102789888000:ℚ) (30999360349189,31159921316120), powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630)⟩,⟨powerIntervalFromScaled (160798491891969023/125000000000000000:ℚ) (14424025606424,14431567056741), powerIntervalFromScaled (53783055540583907/40000000000000000:ℚ) (15382730316446,15392186321622)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778), powerIntervalFromScaled (109425798659/68526592000:ℚ) (27870239118840,28000984473493)⟩,⟨powerIntervalFromScaled (937967745434036613/1000000000000000000:ℚ) (9109369470170,9110580346502), powerIntervalFromScaled (988105872846531581/1000000000000000000:ℚ) (9827219139966,9827463200461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715), powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956)⟩,⟨powerIntervalFromScaled (893887753359836613/1000000000000000000:ℚ) (8492543420938,8494520927247), powerIntervalFromScaled (945148061192831581/1000000000000000000:ℚ) (9211122618636,9212201206840)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1695690209/1007744000:ℚ) (31255890610158,31418962592630), powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109)⟩,⟨powerIntervalFromScaled (1297229230788036613/1000000000000000000:ℚ) (14601180351958,14609068896325), powerIntervalFromScaled (1355924833408131581/1000000000000000000:ℚ) (15571939668489,15581783797175)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (109425798659/68526592000:ℚ) (27870239118840,28000984473493), powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674)⟩,⟨powerIntervalFromScaled (943680231932141411/1000000000000000000:ℚ) (9190293026470,9191398825781), powerIntervalFromScaled (198846577548200509/200000000000000000:ℚ) (9916105755969,9916224795364)⟩⟩,
    ⟨⟨powerIntervalFromScaled (651957046679/411159552000:ℚ) (27444595429984,27571406356956), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604)⟩,⟨powerIntervalFromScaled (901115863046541411/1000000000000000000:ℚ) (8592756858006,8594614032903), powerIntervalFromScaled (190563527506800509/200000000000000000:ℚ) (9320199657810,9321134660206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34722010651/20557977600:ℚ) (31513570058862,31679174079109), powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318)⟩,⟨powerIntervalFromScaled (1308013325934341411/1000000000000000000:ℚ) (14778069331826,14786307515822), powerIntervalFromScaled (273443349301080509/200000000000000000:ℚ) (15760922299726,15771157368364)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674), powerIntervalFromScaled (110169394701/68526592000:ℚ) (28286681903184,28421305635458)⟩,⟨powerIntervalFromScaled (237326033382667983/250000000000000000:ℚ) (9270180494692,9271181567650), powerIntervalFromScaled (500135660339070529/500000000000000000:ℚ) (10003946725933,10003952358792)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604), powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213)⟩,⟨powerIntervalFromScaled (227067413051792983/250000000000000000:ℚ) (8692301965200,8694037964367), powerIntervalFromScaled (480206579276820529/500000000000000000:ℚ) (9428619340607,9429409822254)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21782463149/12848736000:ℚ) (31772399514182,31940556653318), powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396)⟩,⟨powerIntervalFromScaled (329684996549567983/250000000000000000:ℚ) (14954675081656,14963265365541), powerIntervalFromScaled (689225938085970529/500000000000000000:ℚ) (15949660052267,15960288788267)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (110169394701/68526592000:ℚ) (28286681903184,28421305635458), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413)⟩,⟨powerIntervalFromScaled (954839190475674201/1000000000000000000:ℚ) (9349017227690,9349913991246), powerIntervalFromScaled (201244178578012233/200000000000000000:ℚ) (10090613502668,10090743387652)⟩⟩,
    ⟨⟨powerIntervalFromScaled (656786442553/411159552000:ℚ) (27891778758157,28022724014213), powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163)⟩,⟨powerIntervalFromScaled (915348875972974201/1000000000000000000:ℚ) (8791162569772,8792776620665), powerIntervalFromScaled (193586872273012233/200000000000000000:ℚ) (9536364700349,9537009802465)⟩⟩,
    ⟨⟨powerIntervalFromScaled (58303119043/34263296000:ℚ) (32032379792518,32203111190396), powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877)⟩,⟨powerIntervalFromScaled (1329408979409074201/1000000000000000000:ℚ) (15130980305133,15139925064224), powerIntervalFromScaled (277925994627292233/200000000000000000:ℚ) (16138134935476,16149159977570)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413), powerIntervalFromScaled (110912990743/68526592000:ℚ) (28706483030460,28845045016552)⟩,⟨powerIntervalFromScaled (192057029055439523/200000000000000000:ℚ) (9426788804222,9427581740711), powerIntervalFromScaled (253020332008072793/250000000000000000:ℚ) (10176209860175,10176463506770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163), powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666)⟩,⟨powerIntervalFromScaled (184470658336239523/200000000000000000:ℚ) (8889322711291,8890814112510), powerIntervalFromScaled (243845246360922793/250000000000000000:ℚ) (9643418981184,9643917920533)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87779504533/51394944000:ℚ) (32293511707809,32466838562877), powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705)⟩,⟨powerIntervalFromScaled (268004015112359523/200000000000000000:ℚ) (15306967871390,15316269396445), powerIntervalFromScaled (350187697611897793/250000000000000000:ℚ) (16326329123414,16337753022016)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (110912990743/68526592000:ℚ) (28706483030460,28845045016552), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339)⟩,⟨powerIntervalFromScaled (965641742668495951/1000000000000000000:ℚ) (9503481027064,9504170683303), powerIntervalFromScaled (127231544017549217/125000000000000000:ℚ) (10260720755311,10261097603505)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12972859577/8061952000:ℚ) (28342892192125,28478041590666), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790)⟩,⟨powerIntervalFromScaled (929282658834995951/1000000000000000000:ℚ) (8986766638702,8988134759355), powerIntervalFromScaled (122844096573186717/125000000000000000:ℚ) (9749765635242,9750117703522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176208661003/102789888000:ℚ) (32555796071550,32731739640705), powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251)⟩,⟨powerIntervalFromScaled (1350573046777495951/1000000000000000000:ℚ) (15482620812483,15492281310083), powerIntervalFromScaled (176476760428949217/125000000000000000:ℚ) (16514224952376,16526050169941)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339), powerIntervalFromScaled (22331317357/13705318400:ℚ) (29129646795770,29272207218698)⟩,⟨powerIntervalFromScaled (970908729567119909/1000000000000000000:ℚ) (9579079921215,9579666907592), powerIntervalFromScaled (255883423396975219/250000000000000000:ℚ) (10344131365406,10344630786578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790), powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466)⟩,⟨powerIntervalFromScaled (936136739065319909/1000000000000000000:ℚ) (9083478807526,9084723086594), powerIntervalFromScaled (247512366716175219/250000000000000000:ℚ) (9855388319888,9855592883108)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2947638549/1713164800:ℚ) (32819233692806,32997815291251), powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333)⟩,⟨powerIntervalFromScaled (1361067667264819909/1000000000000000000:ℚ) (15657922320949,15667943913885), powerIntervalFromScaled (355704902412850219/250000000000000000:ℚ) (16701804918499,16714033829886)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (22331317357/13705318400:ℚ) (29129646795770,29272207218698), powerIntervalFromScaled (56014192403/34263296000:ℚ) (29342491003539,29487073309027)⟩,⟨powerIntervalFromScaled (15251341484953509/15625000000000000:ℚ) (9653571732185,9654056721746), powerIntervalFromScaled (205825016609152781/200000000000000000:ℚ) (10426427086558,10427048384382)⟩⟩,
    ⟨⟨powerIntervalFromScaled (666445234301/411159552000:ℚ) (28797941206332,28937364951466), powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507)⟩,⟨powerIntervalFromScaled (7366525750728317/7812500000000000:ℚ) (9179443877159,9180563822850), powerIntervalFromScaled (199454162918752781/200000000000000000:ℚ) (9960270895090,9960327392945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (177507964877/102789888000:ℚ) (33083825378229,33265066379333), powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232)⟩,⟨powerIntervalFromScaled (42859491040091393/31250000000000000:ℚ) (15832855747445,15843240475109), powerIntervalFromScaled (286753425773252781/200000000000000000:ℚ) (16889051675449,16901686568291)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (56014192403/34263296000:ℚ) (29342491003539,29487073309027), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585)⟩,⟨powerIntervalFromScaled (964800881716290937/1000000000000000000:ℚ) (9491429250515,9492135195203), powerIntervalFromScaled (1056284403280343821/1000000000000000000:ℚ) (10829049834004,10830280645697)⟩⟩,
    ⟨⟨powerIntervalFromScaled (111476655373/68526592000:ℚ) (29026943257953,29168530624507), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408)⟩,⟨powerIntervalFromScaled (933246107157690937/1000000000000000000:ℚ) (9042651961791,9043948699968), powerIntervalFromScaled (1027733929962643821/1000000000000000000:ℚ) (10405932645025,10406523504320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (89078808407/51394944000:ℚ) (33349571932076,33533493767232), powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013)⟩,⟨powerIntervalFromScaled (1365508974569990937/1000000000000000000:ℚ) (15732295151012,15742470790743), powerIntervalFromScaled (1471734659423143821/1000000000000000000:ℚ) (17543476604717,17557553506566)⟩⟩])

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585), powerIntervalFromScaled (11351557689/6852659200:ℚ) (30202295727900,30355117544944)⟩,⟨powerIntervalFromScaled (974353539339402219/1000000000000000000:ℚ) (9628625925573,9629145163218), powerIntervalFromScaled (1067186797208861673/1000000000000000000:ℚ) (10992007322074,10993490955899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408), powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098)⟩,⟨powerIntervalFromScaled (946073450160902219/1000000000000000000:ℚ) (9224262173570,9225323562196), powerIntervalFromScaled (1041998727024261673/1000000000000000000:ℚ) (10616677807143,10617584399996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11216057543/6424368000:ℚ) (33884532850180,34073880879013), powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712)⟩,⟨powerIntervalFromScaled (1385736151516802219/1000000000000000000:ℚ) (16072402349568,16083288816434), powerIntervalFromScaled (1493573390185661673/1000000000000000000:ℚ) (17923402671318,17938332834556)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (11351557689/6852659200:ℚ) (30202295727900,30355117544944), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142)⟩,⟨powerIntervalFromScaled (98354164716741549/100000000000000000:ℚ) (9761167713139,9761503936179), powerIntervalFromScaled (1077725390342649447/1000000000000000000:ℚ) (11150248087682,11151980530635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339259361993/205579776000:ℚ) (29952817541367,30103236843098), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126)⟩,⟨powerIntervalFromScaled (95859382851411549/100000000000000000:ℚ) (9402614145003,9403439453435), powerIntervalFromScaled (1055958454341049447/1000000000000000000:ℚ) (10824189614388,10825412939202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30126037427/17131648000:ℚ) (34424122833835,34618983474712), powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895)⟩,⟨powerIntervalFromScaled (140572435776091549/100000000000000000:ℚ) (16410715640373,16422319396244), powerIntervalFromScaled (1515176675817949447/1000000000000000000:ℚ) (18301725542482,18317516812615)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142), powerIntervalFromScaled (57501384487/34263296000:ℚ) (31075610388051,31236916700610)⟩,⟨powerIntervalFromScaled (992363303453878687/1000000000000000000:ℚ) (9888956490320,9889113836519), powerIntervalFromScaled (1087898122373265943/1000000000000000000:ℚ) (11303663996807,11305640727344)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126), powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406)⟩,⟨powerIntervalFromScaled (970805455312878687/1000000000000000000:ℚ) (9577595785968,9578184796122), powerIntervalFromScaled (1069611173752865943/1000000000000000000:ℚ) (11028347580780,11029888067741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45513882109/25697472000:ℚ) (34968348232412,35168808362895), powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087)⟩,⟨powerIntervalFromScaled (1425471905003278687/1000000000000000000:ℚ) (16747109971106,16759436837192), powerIntervalFromScaled (1536542683620965943/1000000000000000000:ℚ) (18678312718145,18694972253729)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (57501384487/34263296000:ℚ) (31075610388051,31236916700610), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442)⟩,⟨powerIntervalFromScaled (1000816636446158111/1000000000000000000:ℚ) (10011880552591,10011897515518), powerIntervalFromScaled (548851482820715417/500000000000000000:ℚ) (11452150227951,11454366230960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (344088757867/205579776000:ℚ) (30894509751527,31054047214406), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632)⟩,⟨powerIntervalFromScaled (982706572793758111/1000000000000000000:ℚ) (9749098011422,9749451006898), powerIntervalFromScaled (541477489430215417/500000000000000000:ℚ) (11229034168530,11230891690088)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18335483231/10278988800:ℚ) (35517215358419,35723362313087), powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270)⟩,⟨powerIntervalFromScaled (1444977133482958111/1000000000000000000:ℚ) (17081462577565,17094517741010), powerIntervalFromScaled (778834806012115417/500000000000000000:ℚ) (19053033972182,19070568251025)⟩⟩]))

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442), powerIntervalFromScaled (1172335571/685265920:ℚ) (32410986590946,32585484239527)⟩,⟨powerIntervalFromScaled (243024646824533271/250000000000000000:ℚ) (9596184345700,9596747984769), powerIntervalFromScaled (288108921242869103/250000000000000000:ℚ) (12292049132938,12295669357790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632), powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018)⟩,⟨powerIntervalFromScaled (239373558815133271/250000000000000000:ℚ) (9386907665806,9387753959177), powerIntervalFromScaled (286235756480144103/250000000000000000:ℚ) (12175977019006,12179398167603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7693922341/4282912000:ℚ) (36070730487980,36282652056270), powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774)⟩,⟨powerIntervalFromScaled (356859298727858271/250000000000000000:ℚ) (16780704701325,16793104316248), powerIntervalFromScaled (408858456649044103/250000000000000000:ℚ) (20452145540440,20473037432843)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172335571/685265920:ℚ) (32410986590946,32585484239527), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (492859329547187231/500000000000000000:ℚ) (9792655035119,9792947402489), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10333319167/6046464000:ℚ) (32336799601419,32510557649018), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (489149980070837231/500000000000000000:ℚ) (9685484875000,9685925917322), powerIntervalFromScaled (1170880747582475177/1000000000000000000:ℚ) (12579251077918,12583370588694)⟩⟩,
    ⟨⟨powerIntervalFromScaled (46813185983/25697472000:ℚ) (37191729683091,37415465655774), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (731896484154437231/500000000000000000:ℚ) (17405948022731,17419718941876), powerIntervalFromScaled (1677428297901375177/1000000000000000000:ℚ) (21220463153280,21243257736642)⟩⟩])

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T21Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T21Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T21Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T21Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T21Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T21Pack4Fast.wy smallRowParametersB9T21Pack4Fast.wz smallRowParametersB9T21Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T22Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(7333014273129/8000000000000:ℚ),(3606134273129/8000000000000:ℚ),(9083/250000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071)⟩,⟨powerIntervalFromScaled (2151023900687231/500000000000000000:ℚ) (3574058351,3614706703), powerIntervalFromScaled (78144624415146549/125000000000000000:ℚ) (5044677770761,5049598703634)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (3978399/2141456000:ℚ) (9812917,10449807)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (71058540064109049/125000000000000000:ℚ) (4392380924948,4397533091888)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/535364000:ℚ) (43020478016,44099255071), powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268)⟩,⟨powerIntervalFromScaled (126245720258590771/250000000000000000:ℚ) (3696464538517,3701710137918), powerIntervalFromScaled (886672134326396209/1000000000000000000:ℚ) (8392871541050,8394967059117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/2141456000:ℚ) (9812917,10449807), powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486)⟩,⟨powerIntervalFromScaled (121511656003140771/250000000000000000:ℚ) (3496298412684,3501537716349), powerIntervalFromScaled (882261227527596209/1000000000000000000:ℚ) (8332124101098,8334290719285)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2444473/151161600:ℚ) (1146136337,1194397388), powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352)⟩,⟨powerIntervalFromScaled (118542618306490771/250000000000000000:ℚ) (3372557755467,3377785055509), powerIntervalFromScaled (882147595185596209/1000000000000000000:ℚ) (8330560974004,8332729413410)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/107072800:ℚ) (217412651243,221229281268), powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444)⟩,⟨powerIntervalFromScaled (209123468221916113/250000000000000000:ℚ) (7710057797735,7712915370580), powerIntervalFromScaled (230748731494487687/250000000000000000:ℚ) (8898331667401,8899811734516)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/3212184000:ℚ) (404649368074,410591851486), powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182)⟩,⟨powerIntervalFromScaled (203463867403466113/250000000000000000:ℚ) (7408005543872,7411173189179), powerIntervalFromScaled (226067813573712687/250000000000000000:ℚ) (8636619876707,8638423858526)⟩⟩,
    ⟨⟨powerIntervalFromScaled (559686231/2141456000:ℚ) (522297597556,529353359352), powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562)⟩,⟨powerIntervalFromScaled (199145735518966113/250000000000000000:ℚ) (7180108438393,7183498464537), powerIntervalFromScaled (223126607836662687/250000000000000000:ℚ) (8473434199304,8475434460581)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/1070728000:ℚ) (434375476884,440612506444), powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380)⟩,⟨powerIntervalFromScaled (173772007151238619/200000000000000000:ℚ) (8148412908341,8150790691330), powerIntervalFromScaled (119239776748290071/125000000000000000:ℚ) (9335885097753,9336799302400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/25697472000:ℚ) (658801048660,666996539182), powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865)⟩,⟨powerIntervalFromScaled (168803296821538619/200000000000000000:ℚ) (7811262196907,7814012077382), powerIntervalFromScaled (116434457101090071/125000000000000000:ℚ) (9017674877502,9019003579906)⟩⟩,
    ⟨⟨powerIntervalFromScaled (663312269/2055797760:ℚ) (830276626345,839721814562), powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129)⟩,⟨powerIntervalFromScaled (164062799916258619/200000000000000000:ℚ) (7493792109233,7496873442141), powerIntervalFromScaled (114291012380027571/125000000000000000:ℚ) (8776885914812,8778517674661)⟩⟩])

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5106487/16730125:ℚ) (734802624069,743574466380), powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675)⟩,⟨powerIntervalFromScaled (903306312677078621/1000000000000000000:ℚ) (8623198815832,8625019107229), powerIntervalFromScaled (946582130578362577/1000000000000000000:ℚ) (9231487403537,9232539323039)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/4282912000:ℚ) (981598585900,992009982865), powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476)⟩,⟨powerIntervalFromScaled (877969840196978621/1000000000000000000:ℚ) (8273155634856,8275390668122), powerIntervalFromScaled (921902534395262577/1000000000000000000:ℚ) (8882995501561,8884494855231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9866571953/25697472000:ℚ) (1217326142842,1229034828129), powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467)⟩,⟨powerIntervalFromScaled (850656933197878621/1000000000000000000:ℚ) (7900941580027,7903594471519), powerIntervalFromScaled (898329778701062577/1000000000000000000:ℚ) (8554085816376,8555989623733)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/428291200:ℚ) (917631008788,927648028675), powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295)⟩,⟨powerIntervalFromScaled (90550405653841873/100000000000000000:ℚ) (8653776040649,8655559130692), powerIntervalFromScaled (94865794383783903/100000000000000000:ℚ) (9260990359390,9262003529940)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139838793/3023232000:ℚ) (1169548690621,1181012753476), powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104)⟩,⟨powerIntervalFromScaled (88010222495751873/100000000000000000:ℚ) (8302440577972,8304641709422), powerIntervalFromScaled (92346617565453903/100000000000000000:ℚ) (8904950136202,8906421868397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42616624993/102789888000:ℚ) (1441395136124,1454141823467), powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713)⟩,⟨powerIntervalFromScaled (84891133219661873/100000000000000000:ℚ) (7877336125808,7880014687959), powerIntervalFromScaled (89628153110423903/100000000000000000:ℚ) (8525690899665,8527628789401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/1070728000:ℚ) (1122812724635,1134028869295), powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538)⟩,⟨powerIntervalFromScaled (225772271788094511/250000000000000000:ℚ) (8620178398657,8622002356438), powerIntervalFromScaled (236548707817365939/250000000000000000:ℚ) (9225986093823,9227045223873)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/25697472000:ℚ) (1375587647531,1388047185104), powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423)⟩,⟨powerIntervalFromScaled (219515813840969511/250000000000000000:ℚ) (8274437865373,8276671417345), powerIntervalFromScaled (230229334744965939/250000000000000000:ℚ) (8869171384941,8870688091343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7627827029/17131648000:ℚ) (1686256848079,1699956112713), powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165)⟩,⟨powerIntervalFromScaled (210681002347419511/250000000000000000:ℚ) (7793844649352,7796613197614), powerIntervalFromScaled (222462604731265939/250000000000000000:ℚ) (8436728842953,8438772640237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (862020773/2141456000:ℚ) (1350762102657,1363109616538), powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627)⟩,⟨powerIntervalFromScaled (56004183559943051/62500000000000000:ℚ) (8522717687980,8524659138681), powerIntervalFromScaled (939199464269215623/1000000000000000000:ℚ) (9126799122333,9127987452871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7447895617/17131648000:ℚ) (1599984463527,1613367934423), powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435)⟩,⟨powerIntervalFromScaled (54491936779893051/62500000000000000:ℚ) (8189576851379,8191907826729), powerIntervalFromScaled (914277228182215623/1000000000000000000:ℚ) (8776174621868,8777807263151)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9783459871/20557977600:ℚ) (1952210187803,1966760394165), powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340)⟩,⟨powerIntervalFromScaled (52006895349236801/62500000000000000:ℚ) (7651275477531,7654194734562), powerIntervalFromScaled (879054655754615623/1000000000000000000:ℚ) (8288049812851,8290267622225)⟩⟩]))

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/535364000:ℚ) (1601865305792,1615255883627), powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160)⟩,⟨powerIntervalFromScaled (427260290260873787/500000000000000000:ℚ) (7953267659930,7955863289964), powerIntervalFromScaled (939137833273173797/1000000000000000000:ℚ) (9125926753976,9127116214077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/6424368000:ℚ) (1842993231868,1857215368435), powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141)⟩,⟨powerIntervalFromScaled (416695514761823787/500000000000000000:ℚ) (7668434825405,7671336142211), powerIntervalFromScaled (915025040665573797/1000000000000000000:ℚ) (8786632599606,8788252273111)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6508454567/12848736000:ℚ) (2239538009632,2254821997340), powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861)⟩,⟨powerIntervalFromScaled (391979026175823787/500000000000000000:ℚ) (7014952085235,7018496852877), powerIntervalFromScaled (875370562889173797/1000000000000000000:ℚ) (8237502561493,8239778669463)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (251537533787,255783653192), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/214145600:ℚ) (2174960053976,2190094578160), powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315)⟩,⟨powerIntervalFromScaled (101592476397711419/125000000000000000:ℚ) (7393218006537,7396400387587), powerIntervalFromScaled (112321128352757871/125000000000000000:ℚ) (8557404450049,8559304265291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/8565824000:ℚ) (2385798583228,2401390088141), powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333)⟩,⟨powerIntervalFromScaled (99577372447486419/125000000000000000:ℚ) (7180581595926,7183971170921), powerIntervalFromScaled (109685646737107871/125000000000000000:ℚ) (8266504033034,8268746746008)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29184155449/51394944000:ℚ) (2879378861381,2895719859861), powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069)⟩,⟨powerIntervalFromScaled (92048932863286419/125000000000000000:ℚ) (6403653239785,6407721521524), powerIntervalFromScaled (103515893260195371/125000000000000000:ℚ) (7597984453230,7600959076640)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/267682000:ℚ) (2844755394848,2861057220315), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (421607230257712769/500000000000000000:ℚ) (7800452593716,7803214066228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/12848736000:ℚ) (3005797427238,3022265536333), powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230)⟩,⟨powerIntervalFromScaled (332900898056017907/500000000000000000:ℚ) (5529432510862,5534102746812), powerIntervalFromScaled (413555128638212769/500000000000000000:ℚ) (7584398202821,7587386856619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1077816421/1713164800:ℚ) (3607783248316,3624540703069), powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916)⟩,⟨powerIntervalFromScaled (290273075571717907/500000000000000000:ℚ) (4528972146720,4534086679506), powerIntervalFromScaled (383455837584312769/500000000000000000:ℚ) (6793876610289,6797619823982)⟩⟩])

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231610917500233887/250000000000000000:ℚ) (8946803214607,8948222077545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (371798021/535364000:ℚ) (4483812064670,4500189708230), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (231610917500233887/250000000000000000:ℚ) (8946803214607,8948222077545)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/3212184000:ℚ) (5337492433683,5352746157916), powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (210268908274908887/250000000000000000:ℚ) (7771648622234,7774440879457)⟩⟩]

private theorem firstRLChecked : firstRL.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15276685784945,15306273236264), powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (971279269827796209/1000000000000000000:ℚ) (9584405480196,9584985201913)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13742359821128,13762322560824), powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (681043652270796209/1000000000000000000:ℚ) (5714774881963,5719332967010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/1284873600:ℚ) (16077033513236,16111927411377), powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1021690668721896209/1000000000000000000:ℚ) (10317049875657,10317509394479)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (23353351086524,23443970610085), powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487)⟩,⟨powerIntervalFromScaled (365886890014790937/1000000000000000000:ℚ) (2311861688777,2316691170943), powerIntervalFromScaled (137040283124009049/125000000000000000:ℚ) (11431204048042,11433386130598)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2970405769/2141456000:ℚ) (20474509532682,20541614434515), powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683)⟩,⟨powerIntervalFromScaled (78002734630590937/1000000000000000000:ℚ) (243345828280,244637701088), powerIntervalFromScaled (90323291113959049/125000000000000000:ℚ) (6229537897420,6233740417186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/12848736000:ℚ) (23853209665052,23948084599026), powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772)⟩,⟨powerIntervalFromScaled (415872747867590937/1000000000000000000:ℚ) (2785927468280,2791005369331), powerIntervalFromScaled (140515973090071549/125000000000000000:ℚ) (11855331974799,11858211448460)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/267682000:ℚ) (28095868522913,28228711656487), powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515)⟩,⟨powerIntervalFromScaled (702842449932358111/1000000000000000000:ℚ) (5983153193143,5987533780172), powerIntervalFromScaled (1112048233865961673/1000000000000000000:ℚ) (11670485104731,11673057922927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19305648299/12848736000:ℚ) (24391837923759,24491352295683), powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338)⟩,⟨powerIntervalFromScaled (332439390016958111/1000000000000000000:ℚ) (2010556802871,2015157787072), powerIntervalFromScaled (692571197948261673/1000000000000000000:ℚ) (5856216618777,5860683342965)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41369943763/25697472000:ℚ) (28371351117635,28506766853772), powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937)⟩,⟨powerIntervalFromScaled (730390709404558111/1000000000000000000:ℚ) (6327784743987,6331912357807), powerIntervalFromScaled (1126608756408161673/1000000000000000000:ℚ) (11893409160432,11896352316831)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1785548227/1070728000:ℚ) (30646607819509,30803731911515), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (404640390975337231/500000000000000000:ℚ) (7347429102641,7350656844812), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13364836761/8565824000:ℚ) (26490855328215,26608961552338), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (196852766410637231/500000000000000000:ℚ) (2572280526792,2577262007719), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85890224707/51394944000:ℚ) (30790810327106,30949337136937), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (411850516355187231/500000000000000000:ℚ) (7538904561301,7541939943361), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])))

private theorem firstRRChecked : firstRR.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T22Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T22Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/535364000:ℚ) (953021316296,963258959778), powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (54191120964221549/125000000000000000:ℚ) (2959872281893,2965011340337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/803046000:ℚ) (390572664696,396372211695), powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (61221729109221549/125000000000000000:ℚ) (3535420273041,3540662062631)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (221487453/428291200:ℚ) (2343915501633,2359423232671), powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847)⟩,⟨powerIntervalFromScaled (48918336519115771/250000000000000000:ℚ) (929030884550,932181786751), powerIntervalFromScaled (246157814165447427/500000000000000000:ℚ) (3562177828418,3567420962596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2586672551/6424368000:ℚ) (1351463427179,1363814134160), powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495)⟩,⟨powerIntervalFromScaled (79489904977915771/250000000000000000:ℚ) (1884276179004,1888762752797), powerIntervalFromScaled (295780417888147427/500000000000000000:ℚ) (4654677081624,4659751789517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5357254913/12848736000:ℚ) (1459419662274,1472242579386), powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804)⟩,⟨powerIntervalFromScaled (74335399645190771/250000000000000000:ℚ) (1708964918923,1713272452443), powerIntervalFromScaled (290382606133397427/500000000000000000:ℚ) (4531461647052,4536575438923)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (2586672551/4282912000:ℚ) (3297653857312,3314324630847), powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401)⟩,⟨powerIntervalFromScaled (169490269784779513/500000000000000000:ℚ) (2068438899502,2073088499497), powerIntervalFromScaled (119975264782210317/250000000000000000:ℚ) (3432091685886,3437325554347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1257747833/2569747200:ℚ) (2076571970777,2091461892495), powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289)⟩,⟨powerIntervalFromScaled (236448920590379513/500000000000000000:ℚ) (3359381015363,3364606660105), powerIntervalFromScaled (150502311945585317/250000000000000000:ℚ) (4774911619664,4779943708868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772306339/1511616000:ℚ) (2282263909229,2297642105804), powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514)⟩,⟨powerIntervalFromScaled (223117667329129513/500000000000000000:ℚ) (3087077256681,3092251762558), powerIntervalFromScaled (145360013484285317/250000000000000000:ℚ) (4539133519088,4544245015441)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (5545143123/8565824000:ℚ) (3841633669238,3858375692401), powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716)⟩,⟨powerIntervalFromScaled (363068486181394803/1000000000000000000:ℚ) (2285967681339,2290779836985), powerIntervalFromScaled (498098841895496209/1000000000000000000:ℚ) (3623292926208,3628538060739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13692872393/25697472000:ℚ) (2503393674859,2519202676289), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (508781062858394803/1000000000000000000:ℚ) (3737031860068,3742276825229), powerIntervalFromScaled (631922841333396209/1000000000000000000:ℚ) (5124400600837,5129284699984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28673113463/51394944000:ℚ) (2769617555591,2785827741514), powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675)⟩,⟨powerIntervalFromScaled (475281527885494803/1000000000000000000:ℚ) (3384074747191,3389303433934), powerIntervalFromScaled (605300453260196209/1000000000000000000:ℚ) (4812983554240,4818001244169)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4431204831008,4447628910716), powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259)⟩,⟨powerIntervalFromScaled (101154210626541113/250000000000000000:ℚ) (2676775652819,2681807329219), powerIntervalFromScaled (9432558005177247/20000000000000000:ℚ) (3346248269675,3351472191358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693)⟩,⟨powerIntervalFromScaled (139071429415691113/250000000000000000:ℚ) (4255940870656,4261124588305), powerIntervalFromScaled (12346838414245247/20000000000000000:ℚ) (4953081053366,4958042088910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51813019/85658240:ℚ) (3308822367988,3325498493675), powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464)⟩,⟨powerIntervalFromScaled (129766478996416113/250000000000000000:ℚ) (3847575314560,3852815386459), powerIntervalFromScaled (11677322931217247/20000000000000000:ℚ) (4566747891306,4571850972427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (12205680309/17131648000:ℚ) (4743274582698,4759382810259), powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507)⟩,⟨powerIntervalFromScaled (404864285202318721/1000000000000000000:ℚ) (2679160441219,2684193194427), powerIntervalFromScaled (117602183208112687/250000000000000000:ℚ) (3333655766218,3338877966746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1229277079/2055797760:ℚ) (3226061704235,3242694058693), powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077)⟩,⟨powerIntervalFromScaled (562527146445318721/1000000000000000000:ℚ) (4325673667786,4330842026446), powerIntervalFromScaled (155532505169687687/250000000000000000:ℚ) (5009137649860,5014074426458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (64590320737/102789888000:ℚ) (3598135434240,3614892075464), powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601)⟩,⟨powerIntervalFromScaled (521383614592918721/1000000000000000000:ℚ) (3872625462710,3877863792100), powerIntervalFromScaled (146230661919562687/250000000000000000:ℚ) (4578789640943,4583888977889)⟩⟩])

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (1257747833/1713164800:ℚ) (5066963287131,5082645421507), powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396)⟩,⟨powerIntervalFromScaled (80293845410918619/200000000000000000:ℚ) (2646497935356,2651515676137), powerIntervalFromScaled (465563562120196449/1000000000000000000:ℚ) (3283758513955,3288973225498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15923660519/25697472000:ℚ) (3489277572520,3506016809077), powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091)⟩,⟨powerIntervalFromScaled (113032555117018619/200000000000000000:ℚ) (4355226905323,4360388270059), powerIntervalFromScaled (623332133581296449/1000000000000000000:ℚ) (5023242390860,5028172922430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33502509337/51394944000:ℚ) (3900724403716,3917452127601), powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999)⟩,⟨powerIntervalFromScaled (103978080378858619/200000000000000000:ℚ) (3856480682051,3861720161028), powerIntervalFromScaled (582187450461696449/1000000000000000000:ℚ) (4547634970177,4552743901218)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (12949276351/17131648000:ℚ) (5402340890826,5417482553396), powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694)⟩,⟨powerIntervalFromScaled (411927302248840109/1000000000000000000:ℚ) (2747511778226,2752574118394), powerIntervalFromScaled (444874861921077007/1000000000000000000:ℚ) (3073377357152,3078548409911)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32962715101/51394944000:ℚ) (3763792523492,3780547068091), powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430)⟩,⟨powerIntervalFromScaled (578649664575240109/1000000000000000000:ℚ) (4507437635591,4512558495914), powerIntervalFromScaled (608729698654477007/1000000000000000000:ℚ) (4852752979669,4857755170287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23139905537/34263296000:ℚ) (4216687105600,4233270804999), powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540)⟩,⟨powerIntervalFromScaled (531235452764240109/1000000000000000000:ℚ) (3979672624730,3984900924665), powerIntervalFromScaled (563440240443677007/1000000000000000000:ℚ) (4335905023721,4341070993532)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (26270350723/34263296000:ℚ) (5574434438651,5589261701694), powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119)⟩,⟨powerIntervalFromScaled (101841628492254523/250000000000000000:ℚ) (2703313633165,2708357122246), powerIntervalFromScaled (54989039726202571/125000000000000000:ℚ) (3023567046129,3028724807559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13408164853/20557977600:ℚ) (3905311635551,3922038078430), powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770)⟩,⟨powerIntervalFromScaled (144281630150979523/250000000000000000:ℚ) (4490165726443,4495291555933), powerIntervalFromScaled (75853074764952571/125000000000000000:ℚ) (4830646603352,4835657467022)⟩⟩,
    ⟨⟨powerIntervalFromScaled (141254131159/205579776000:ℚ) (4379713412282,4396180196540), powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593)⟩,⟨powerIntervalFromScaled (131879649680404523/250000000000000000:ℚ) (3939178949845,3944411532183), powerIntervalFromScaled (69923052555815071/125000000000000000:ℚ) (4290516936914,4295693240816)⟩⟩]))

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807)⟩ ![
    ⟨⟨powerIntervalFromScaled (3330268593/4282912000:ℚ) (5749475704824,5763958457119), powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807)⟩,⟨powerIntervalFromScaled (401913053463878621/1000000000000000000:ℚ) (2650760672823,2655780405309), powerIntervalFromScaled (6782150788068357/15625000000000000:ℚ) (2965131454317,2970272130463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8519527291/12848736000:ℚ) (4049684629436,4066358390770), powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566)⟩,⟨powerIntervalFromScaled (574719426587978621/1000000000000000000:ℚ) (4462912564560,4468046042219), powerIntervalFromScaled (9438074343362107/15625000000000000:ℚ) (4798354199237,4803377473101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17958603637/25697472000:ℚ) (4546118587024,4562437609593), powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412)⟩,⟨powerIntervalFromScaled (522865731103378621/1000000000000000000:ℚ) (3888671162275,3893908254114), powerIntervalFromScaled (8662396284630857/15625000000000000:ℚ) (4234868697802,4240056737662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1052459267008,1063285319807), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (5402789353/6852659200:ℚ) (5927472986400,5941580620807), powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200)⟩,⟨powerIntervalFromScaled (395570787150684417/1000000000000000000:ℚ) (2590051063383,2595041501033), powerIntervalFromScaled (427315094345262577/1000000000000000000:ℚ) (2898278543176,2903397657782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69271612391/102789888000:ℚ) (4196920939226,4213516889566), powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265)⟩,⟨powerIntervalFromScaled (571432143544184417/1000000000000000000:ℚ) (4425778022968,4430921539973), powerIntervalFromScaled (600370299062662577/1000000000000000000:ℚ) (4755988011458,4761027097148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2864382883/4030976000:ℚ) (4715914104228,4732053844412), powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193)⟩,⟨powerIntervalFromScaled (517280422251384417/1000000000000000000:ℚ) (3828312129484,3833553383370), powerIntervalFromScaled (548470982562462577/1000000000000000000:ℚ) (4169132866713,4174333426718)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (13692872393/17131648000:ℚ) (6108434488306,6122135906200), powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352)⟩,⟨powerIntervalFromScaled (36969931643271873/100000000000000000:ℚ) (2347033361792,2351885717007), powerIntervalFromScaled (42957759588603903/100000000000000000:ℚ) (2920658101460,2925784676229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35193503227/51394944000:ℚ) (4347029876278,4363522342265), powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280)⟩,⟨powerIntervalFromScaled (55169608203991873/100000000000000000:ℚ) (4204890090731,4210084022038), powerIntervalFromScaled (60571805708883903/100000000000000000:ℚ) (4817821074668,4822836904202)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14849822497/20557977600:ℚ) (4889111285020,4905039555193), powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970)⟩,⟨powerIntervalFromScaled (49279081177091873/100000000000000000:ℚ) (3567187110813,3572430464818), powerIntervalFromScaled (55150991621463903/100000000000000000:ℚ) (4202823436532,4208017762787)⟩⟩])

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536)⟩ ![
    ⟨⟨powerIntervalFromScaled (7032335207/8565824000:ℚ) (6479282525734,6492076270352), powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755)⟩,⟨powerIntervalFromScaled (88004022607669511/250000000000000000:ℚ) (2185311924065,2190052710586), powerIntervalFromScaled (102636962789890939/250000000000000000:ℚ) (2734119961817,2739176697978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3630889729/5139494400:ℚ) (4655902285010,4672108614280), powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258)⟩,⟨powerIntervalFromScaled (135045383920094511/250000000000000000:ℚ) (4077667036300,4082882555123), powerIntervalFromScaled (148221468807990939/250000000000000000:ℚ) (4669871618610,4674941182472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12777301737/17131648000:ℚ) (5245755182484,5261161316970), powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426)⟩,⟨powerIntervalFromScaled (119077878015894511/250000000000000000:ℚ) (3394762363963,3399992287575), powerIntervalFromScaled (133475146371140939/250000000000000000:ℚ) (4008788001379,4014012859086)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (613767048276,621602343536), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2887293687/3426329600:ℚ) (6862083698202,6873839583755), powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315)⟩,⟨powerIntervalFromScaled (20677754030643051/62500000000000000:ℚ) (1996518220556,2001107058079), powerIntervalFromScaled (388067304714715623/1000000000000000000:ℚ) (2518798235771,2523751699531)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37424291353/51394944000:ℚ) (4976374022467,4992185131258), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (32825669410674301/62500000000000000:ℚ) (3914100834195,3919335771665), powerIntervalFromScaled (576638272288215623/1000000000000000000:ℚ) (4484633566145,4489760967256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79078508359/102789888000:ℚ) (5616137950109,5630885367426), powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489)⟩,⟨powerIntervalFromScaled (28510207204555551/62500000000000000:ℚ) (3187627397994,3192824620565), powerIntervalFromScaled (512661879524015623/1000000000000000000:ℚ) (3778624853135,3783868516585)⟩⟩])

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194)⟩ ![
    ⟨⟨powerIntervalFromScaled (1851033307/2141456000:ℚ) (7256900549542,7267484608315), powerIntervalFromScaled (814772927/856582400:ℚ) (8957532137383,8962015703259)⟩,⟨powerIntervalFromScaled (88664234005923787/500000000000000000:ℚ) (804924096547,807819117327), powerIntervalFromScaled (48796872158182871/125000000000000000:ℚ) (2540645430161,2545610532433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564)⟩,⟨powerIntervalFromScaled (198405687640673787/500000000000000000:ℚ) (2601891534527,2606887843456), powerIntervalFromScaled (73151685243945371/125000000000000000:ℚ) (4582106245562,4587204543337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10186650787/12848736000:ℚ) (6000345075941,6014292100489), powerIntervalFromScaled (7595999837/8565824000:ℚ) (7677056906969,7686287092409)⟩,⟨powerIntervalFromScaled (152450664548423787/500000000000000000:ℚ) (1772619925887,1776995303568), powerIntervalFromScaled (64503815578195371/125000000000000000:ℚ) (3814845387064,3820087385288)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (103086555528,105252623194), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (814772927/856582400:ℚ) (8957532137383,8962015703259), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (15154947201967907/500000000000000000:ℚ) (61410690042,61857950239), powerIntervalFromScaled (115968393130962769/500000000000000000:ℚ) (1190101713691,1193716749400)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/12848736000:ℚ) (6755130788302,6767186630564), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (137891377962317907/500000000000000000:ℚ) (1531504572368,1535604685912), powerIntervalFromScaled (226088460585012769/500000000000000000:ℚ) (3147132039589,3152320665123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7595999837/8565824000:ℚ) (7677056906969,7686287092409), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (78752087632117907/500000000000000000:ℚ) (677265214413,679868360332), powerIntervalFromScaled (179992154651662769/500000000000000000:ℚ) (2257736895486,2262529684282)⟩⟩])

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2813698727567/10000000000000:ℚ) (1576907344776,1581063190974)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (595210668134115623/1000000000000000000:ℚ) (4696568038514,4701628394021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7048248803/6424368000:ℚ) (12250372290697,12261731312561), powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (268702699484615623/1000000000000000000:ℚ) (1474570870403,1478598375722)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (489289889675715623/1000000000000000000:ℚ) (3530332960427,3535574461794)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (5561056719/4282912000:ℚ) (17716821103933,17763149935992), powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668)⟩,⟨powerIntervalFromScaled (91903918557498619/200000000000000000:ℚ) (3221847364805,3227051280213), powerIntervalFromScaled (81444076505190071/125000000000000000:ℚ) (5357903896483,5362670047183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (894817157/755808000:ℚ) (14473613514698,14498070249497), powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990)⟩,⟨powerIntervalFromScaled (27039766772798619/200000000000000000:ℚ) (542196786346,544453317306), powerIntervalFromScaled (38912152396715071/125000000000000000:ℚ) (1827041493423,1831472283788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32446791259/25697472000:ℚ) (16665032454001,16703942151408), powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125)⟩,⟨powerIntervalFromScaled (70868145558858619/200000000000000000:ℚ) (2206364547406,2211120797951), powerIntervalFromScaled (69021582598402571/125000000000000000:ℚ) (4210182112475,4215375025854)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (11493911459/8565824000:ℚ) (19039702323203,19095768503668), powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520)⟩,⟨powerIntervalFromScaled (561719059673318721/1000000000000000000:ℚ) (4316625256451,4321795699040), powerIntervalFromScaled (166884981913562687/250000000000000000:ℚ) (5550471431668,5555129376624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31539177401/25697472000:ℚ) (15661101827906,15693214574990), powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490)⟩,⟨powerIntervalFromScaled (223859010143618721/1000000000000000000:ℚ) (1130210449682,1133726971431), powerIntervalFromScaled (80093921237812687/250000000000000000:ℚ) (1905168155565,1909674469802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (263954041/201548800:ℚ) (18053205909879,18101968991125), powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361)⟩,⟨powerIntervalFromScaled (463069418340918721/1000000000000000000:ℚ) (3258165098448,3263375550495), powerIntervalFromScaled (142939530934587687/250000000000000000:ℚ) (4429456087106,4434598629486)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (23359620939/17131648000:ℚ) (19720592567207,19781837365520), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (149308595063191113/250000000000000000:ℚ) (4719845841985,4724897991865), powerIntervalFromScaled (14149639622835247/20000000000000000:ℚ) (6040769585364,6045109804556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12838749773/10278988800:ℚ) (16273966899157,16310194938490), powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432)⟩,⟨powerIntervalFromScaled (63142953361941113/250000000000000000:ℚ) (1347414656674,1351268482415), powerIntervalFromScaled (7067717622057247/20000000000000000:ℚ) (2197709508808,2202459436699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (137031258847/102789888000:ℚ) (18769973847247,18824019326361), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (125543127064191113/250000000000000000:ℚ) (3666537230212,3671782891267), powerIntervalFromScaled (12310369469691247/20000000000000000:ℚ) (4931785138318,4936755153547)⟩⟩])))

private theorem secondRLRChecked : secondRLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586)⟩ ![
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883)⟩,⟨powerIntervalFromScaled (324698477572309183/500000000000000000:ℚ) (5332102496922,5336882404548), powerIntervalFromScaled (710458162707596209/1000000000000000000:ℚ) (6077820546142,6082134392416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4081821433/3212184000:ℚ) (16899636216195,16940174977432), powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833)⟩,⟨powerIntervalFromScaled (148955175991509183/500000000000000000:ℚ) (1713728544362,1718041270548), powerIntervalFromScaled (352887600802596209/1000000000000000000:ℚ) (2193197171967,2197943784255)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (56261322301/41115955200:ℚ) (19873621602954,19936045310119)⟩,⟨powerIntervalFromScaled (279069922178309183/500000000000000000:ℚ) (4276619122034,4281798453775), powerIntervalFromScaled (620486739831196209/1000000000000000000:ℚ) (4989876683992,4994821897195)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2328813580155,2344290271586), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (47834635941/34263296000:ℚ) (20766351621867,20835759538883), powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036)⟩,⟨powerIntervalFromScaled (333360427834997831/500000000000000000:ℚ) (5540553992211,5545217745138), powerIntervalFromScaled (145812528076620161/200000000000000000:ℚ) (6311032102948,6315172643951)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131733679919/102789888000:ℚ) (17217285607863,17260053919833), powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846)⟩,⟨powerIntervalFromScaled (155907127134797831/500000000000000000:ℚ) (1831463347086,1835898537328), powerIntervalFromScaled (73602395432820161/200000000000000000:ℚ) (2331446221693,2336288533588)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56261322301/41115955200:ℚ) (19873621602954,19936045310119), powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014)⟩,⟨powerIntervalFromScaled (288723926889347831/500000000000000000:ℚ) (4493807799641,4498932589160), powerIntervalFromScaled (128227758736180161/200000000000000000:ℚ) (5233621483201,5238452257419)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165)⟩ ![
    ⟨⟨powerIntervalFromScaled (1417836293/1007744000:ℚ) (21121470486911,21193706190036), powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123)⟩,⟨powerIntervalFromScaled (136747092511408423/200000000000000000:ℚ) (5747706012603,5752243267316), powerIntervalFromScaled (747363300202942527/1000000000000000000:ℚ) (6543102389999,6547058290050)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66424536991/51394944000:ℚ) (17538151757386,17583199557846), powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731)⟩,⟨powerIntervalFromScaled (65080717920908423/200000000000000000:ℚ) (1948875689767,1953422249749), powerIntervalFromScaled (382826932563742527/1000000000000000000:ℚ) (2469406908042,2474333060424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47286884907/34263296000:ℚ) (20249128286173,20314467723014), powerIntervalFromScaled (286136007379/205579776000:ℚ) (20628457392128,20696774774909)⟩,⟨powerIntervalFromScaled (119300248496648423/200000000000000000:ℚ) (4711408737744,4716463880713), powerIntervalFromScaled (661542669581542527/1000000000000000000:ℚ) (5477984661924,5482684472730)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2650658354700,2666704379165), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (48578231983/34263296000:ℚ) (21479863656200,21554981081123), powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312)⟩,⟨powerIntervalFromScaled (700437742872994803/1000000000000000000:ℚ) (5953358336764,5957759489565), powerIntervalFromScaled (7653568410300357/10000000000000000:ℚ) (6773822573997,6777583287253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26792893609/20557977600:ℚ) (17862239822076,17909617404731), powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837)⟩,⟨powerIntervalFromScaled (338675359460594803/1000000000000000000:ℚ) (2065726951045,2070374325334), powerIntervalFromScaled (3973292016825357/10000000000000000:ℚ) (2606838799538,2611837538871)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286136007379/205579776000:ℚ) (20628457392128,20696774774909), powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755)⟩,⟨powerIntervalFromScaled (615297116465794803/1000000000000000000:ℚ) (4929201883437,4934172979030), powerIntervalFromScaled (6816952135743357/10000000000000000:ℚ) (5722740525437,5727293596595)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246)⟩ ![
    ⟨⟨powerIntervalFromScaled (12237507501/8565824000:ℚ) (21841535913014,21919589330312), powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525)⟩,⟨powerIntervalFromScaled (358412370559263413/500000000000000000:ℚ) (6157317085730,6161573263481), powerIntervalFromScaled (195760011828135317/250000000000000000:ℚ) (7002989986884,7006545748854)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33769965527/25697472000:ℚ) (18189554924289,18239312936837), powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158)⟩,⟨powerIntervalFromScaled (175813321123013413/500000000000000000:ℚ) (2181791155819,2186529328037), powerIntervalFromScaled (102878901068960317/250000000000000000:ℚ) (2743512835775,2748573512291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (72137676329/51394944000:ℚ) (21011615080746,21082973055755), powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162)⟩,⟨powerIntervalFromScaled (316916328945863413/500000000000000000:ℚ) (5146975022956,5151848370098), powerIntervalFromScaled (175398338994060317/250000000000000000:ℚ) (5967670820914,5972062121019)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (2995351890798,3011810428246), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (1972873121/1370531840:ℚ) (22206492011069,22287536024525), powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870)⟩,⟨powerIntervalFromScaled (732893575267213803/1000000000000000000:ℚ) (6359394419121,6363497469467), powerIntervalFromScaled (400204892306800169/500000000000000000:ℚ) (7230407841420,7233749659941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (136195256171/102789888000:ℚ) (18520102151951,18572291594158), powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867)⟩,⟨powerIntervalFromScaled (364254589355413803/1000000000000000000:ℚ) (2296853827994,2301673318596), powerIntervalFromScaled (212691520356650169/500000000000000000:ℚ) (2879210386083,2884322950101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96988467751/68526592000:ℚ) (21398607469987,21473069111162), powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063)⟩,⟨powerIntervalFromScaled (652105121159013803/1000000000000000000:ℚ) (5364523248951,5369285841754), powerIntervalFromScaled (360617053466450169/500000000000000000:ℚ) (6212564257117,6216779495490)⟩⟩])

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058)⟩ ![
    ⟨⟨powerIntervalFromScaled (24846813023/17131648000:ℚ) (22574736674925,22658826219870), powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175)⟩,⟨powerIntervalFromScaled (379630584518545199/500000000000000000:ℚ) (6695380976000,6699209324739), powerIntervalFromScaled (31947566859939339/40000000000000000:ℚ) (7207778760274,7211142328658)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68655325117/51394944000:ℚ) (18853886559070,18908558780867), powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882)⟩,⟨powerIntervalFromScaled (193588078725795199/500000000000000000:ℚ) (2510377413081,2515326318866), powerIntervalFromScaled (16876369058767339/40000000000000000:ℚ) (2845025455214,2850125824072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29338010119/20557977600:ℚ) (21789440636483,21867069443063), powerIntervalFromScaled (196391633439/137053184000:ℚ) (21986299398999,22065535732771)⟩,⟨powerIntervalFromScaled (340365782596445199/500000000000000000:ℚ) (5710960702797,5715521183041), powerIntervalFromScaled (28826802982323339/40000000000000000:ℚ) (6205488585348,6209709106141)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (77/128:ℚ) (3269020636303,3285676901058), powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921)⟩ ![
    ⟨⟨powerIntervalFromScaled (99759050113/68526592000:ℚ) (22760093687578,22845726702175), powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050)⟩,⟨powerIntervalFromScaled (767177134371795751/1000000000000000000:ℚ) (6797302323307,6801042539218), powerIntervalFromScaled (807012306069746993/1000000000000000000:ℚ) (7317448611403,7320705834077)⟩⟩,
    ⟨⟨powerIntervalFromScaled (275736694531/205579776000:ℚ) (19021994275153,19077927251882), powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847)⟩,⟨powerIntervalFromScaled (393367193129295751/1000000000000000000:ℚ) (2569061229400,2574041069043), powerIntervalFromScaled (428477798449446993/1000000000000000000:ℚ) (2909772703172,2914895679972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196391633439/137053184000:ℚ) (21986299398999,22065535732771), powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366)⟩,⟨powerIntervalFromScaled (689797705513895751/1000000000000000000:ℚ) (5822087213985,5826576433023), powerIntervalFromScaled (730163862901346993/1000000000000000000:ℚ) (6324922251762,6329052078903)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3363149651211,3379849376921), powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545)⟩ ![
    ⟨⟨powerIntervalFromScaled (50065424067/34263296000:ℚ) (22946274600380,23033464942050), powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026)⟩,⟨powerIntervalFromScaled (155002445324859779/200000000000000000:ℚ) (6898656401190,6902306817085), powerIntervalFromScaled (815255133285186741/1000000000000000000:ℚ) (7426570533407,7429719619271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (138426044297/102789888000:ℚ) (19190913166238,19248119865847), powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441)⟩,⟨powerIntervalFromScaled (79895216642019779/200000000000000000:ℚ) (2627381297057,2632389985250), powerIntervalFromScaled (434964705826686741/1000000000000000000:ℚ) (2974161376109,2979304798827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (295794799127/205579776000:ℚ) (22184120616150,22264980510366), powerIntervalFromScaled (594004296191/411159552000:ℚ) (22382905036165,22465404576593)⟩,⟨powerIntervalFromScaled (139759365640259779/200000000000000000:ℚ) (5933053822640,5937468868957), powerIntervalFromScaled (739591434641886741/1000000000000000000:ℚ) (6444226704169,6448262729709)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (79/128:ℚ) (3458738017800,3475469618545), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (20100529231/13705318400:ℚ) (23133279995876,23222041563026), powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781)⟩,⟨powerIntervalFromScaled (391383054198629513/500000000000000000:ℚ) (6999421655828,7002980691809), powerIntervalFromScaled (4117086455744059/5000000000000000:ℚ) (7535122104310,7538161353914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (277967482657/205579776000:ℚ) (19360643854757,19419137288441), powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203)⟩,⟨powerIntervalFromScaled (202751247142679513/500000000000000000:ℚ) (2685314406371,2690349924318), powerIntervalFromScaled (2206847953955059/5000000000000000:ℚ) (3038167592329,3043329370068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (594004296191/411159552000:ℚ) (22382905036165,22465404576593), powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587)⟩,⟨powerIntervalFromScaled (353864306213079513/500000000000000000:ℚ) (6043837238009,6048175285901), powerIntervalFromScaled (3744762227147059/5000000000000000:ℚ) (6563377947619,6567317153148)⟩⟩]))

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346)⟩ ![
    ⟨⟨powerIntervalFromScaled (6304652761/4282912000:ℚ) (23321110454860,23411457186781), powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161)⟩,⟨powerIntervalFromScaled (395219223077344463/500000000000000000:ℚ) (7099576852688,7103043015448), powerIntervalFromScaled (415749210905147427/500000000000000000:ℚ) (7643081218284,7646009023156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3488535959/2569747200:ℚ) (19531186961117,19590980183203), powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544)⟩,⟨powerIntervalFromScaled (205723048390194463/500000000000000000:ℚ) (2742837869385,2747898264279), powerIntervalFromScaled (223846049824297427/500000000000000000:ℚ) (3101767973556,3106946086021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12425395711/8565824000:ℚ) (22582653404800,22666808729587), powerIntervalFromScaled (119766738413/82231910400:ℚ) (22783366465363,22869193764891)⟩,⟨powerIntervalFromScaled (358296370574344463/500000000000000000:ℚ) (6154414527540,6158672836691), powerIntervalFromScaled (379123277491647427/500000000000000000:ℚ) (6682352338733,6686191794991)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (81/128:ℚ) (3654307660363,3671067397346), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (101246242197/68526592000:ℚ) (23509766556391,23601712433161), powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184)⟩,⟨powerIntervalFromScaled (798028910132437611/1000000000000000000:ℚ) (7199101070565,7202472952670), powerIntervalFromScaled (839498171466924853/1000000000000000000:ℚ) (7750426079850,7753240921815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (280198270783/205579776000:ℚ) (19702543103708,19763649211544), powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763)⟩,⟨powerIntervalFromScaled (417306564864137611/1000000000000000000:ℚ) (2799929502816,2805012887289), powerIntervalFromScaled (453931882724824853/1000000000000000000:ℚ) (3164939629150,3170132126100)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119766738413/82231910400:ℚ) (22783366465363,22869193764891), powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475)⟩,⟨powerIntervalFromScaled (725388901029637611/1000000000000000000:ℚ) (6264763107249,6268939022299), powerIntervalFromScaled (767473426996024853/1000000000000000000:ℚ) (6801126576473,6804863442944)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876)⟩ ![
    ⟨⟨powerIntervalFromScaled (50809020109/34263296000:ℚ) (23699248877799,23792807920184), powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054)⟩,⟨powerIntervalFromScaled (201384293562848589/250000000000000000:ℚ) (7297973695897,7301249975063), powerIntervalFromScaled (423708095134971373/500000000000000000:ℚ) (7857135198355,7859835648842)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8273931319/6046464000:ℚ) (19874712898925,19937145032763), powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066)⟩,⟨powerIntervalFromScaled (105770894090998589/250000000000000000:ℚ) (2856567612166,2861672163704), powerIntervalFromScaled (230044297135571373/500000000000000000:ℚ) (3227660141353,3232865142020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (300624195001/205579776000:ℚ) (22985044958725,23072560475475), powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756)⟩,⟨powerIntervalFromScaled (183529195585998589/250000000000000000:ℚ) (6374860732571,6378951682668), powerIntervalFromScaled (388316364520071373/500000000000000000:ℚ) (6919677693374,6923309217868)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (83/128:ℚ) (3855758902557,3872497880876), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (101989838239/68526592000:ℚ) (23889557994702,23984744264054), powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178)⟩,⟨powerIntervalFromScaled (406481458016911281/500000000000000000:ℚ) (7396174417331,7399353855689), powerIntervalFromScaled (855252132235349667/1000000000000000000:ℚ) (7963187382717,7965772102053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (282429058909/205579776000:ℚ) (20047696961174,20111468304066), powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574)⟩,⟨powerIntervalFromScaled (214388406340511281/500000000000000000:ℚ) (2912730976851,2917854937189), powerIntervalFromScaled (466161892374949667/1000000000000000000:ℚ) (3289907551475,3295123243961)⟩⟩,
    ⟨⟨powerIntervalFromScaled (201221029313/137053184000:ℚ) (23187689623344,23276909651756), powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614)⟩,⟨powerIntervalFromScaled (371388039449011281/500000000000000000:ℚ) (6484685489683,6488688988022), powerIntervalFromScaled (785724132478949667/1000000000000000000:ℚ) (7037983047230,7041506565453)⟩⟩]))

private theorem secondRRLRLLChecked : secondRRLRLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997)⟩ ![
    ⟨⟨powerIntervalFromScaled (5118081813/3426329600:ℚ) (24080694481011,24177522079178), powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169)⟩,⟨powerIntervalFromScaled (820305816522553307/1000000000000000000:ℚ) (7493683220545,7496764663898), powerIntervalFromScaled (86300565515568327/100000000000000000:ℚ) (8068561736378,8071029473074)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70886113243/51394944000:ℚ) (20221495902896,20286619680574), powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343)⟩,⟨powerIntervalFromScaled (434385958711053307/1000000000000000000:ℚ) (2968398836331,2973540510815), powerIntervalFromScaled (47215143887308327/100000000000000000:ℚ) (3351660346958,3356884987605)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151519446469/102789888000:ℚ) (23391301195278,23482242081614), powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414)⟩,⟨powerIntervalFromScaled (751366487949253307/1000000000000000000:ℚ) (6594215787264,6598129430616), powerIntervalFromScaled (79474731238018327/100000000000000000:ℚ) (7156020313182,7159433248295)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (85/128:ℚ) (4063120508919,4079788164997), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (6043143193/4030976000:ℚ) (24272658908948,24371141978169), powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867)⟩,⟨powerIntervalFromScaled (827565560203508739/1000000000000000000:ℚ) (7590480383305,7593462760374), powerIntervalFromScaled (870676420516413289/1000000000000000000:ℚ) (8173237652494,8175587242523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (56931969407/41115955200:ℚ) (20396110334573,20462599815343), powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378)⟩,⟨powerIntervalFromScaled (439910702766008739/1000000000000000000:ℚ) (3023550877100,3028708634026), powerIntervalFromScaled (478056899267513289/1000000000000000000:ℚ) (3412897449235,3418129361973)⟩⟩,
    ⟨⟨powerIntervalFromScaled (608492483813/411159552000:ℚ) (23595880408205,23688558550414), powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020)⟩,⟨powerIntervalFromScaled (759887710129208739/1000000000000000000:ℚ) (6703430348663,6707251816895), powerIntervalFromScaled (803701947431713289/1000000000000000000:ℚ) (7273767476188,7277067338353)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677)⟩ ![
    ⟨⟨powerIntervalFromScaled (51552616151/34263296000:ℚ) (24465451849054,24565604571867), powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342)⟩,⟨powerIntervalFromScaled (834741834929706387/1000000000000000000:ℚ) (7686546470730,7689428792391), powerIntervalFromScaled (878264093414032937/1000000000000000000:ℚ) (8277194809331,8279425175392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (142887620549/102789888000:ℚ) (20571540864745,20639409359378), powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645)⟩,⟨powerIntervalFromScaled (445350736498806387/1000000000000000000:ℚ) (3078167220501,3083339490441), powerIntervalFromScaled (483877942644332937/1000000000000000000:ℚ) (3473598202339,3478835778015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (814542909/548212736:ℚ) (23801427993438,23895859841020), powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816)⟩,⟨powerIntervalFromScaled (768339449368106387/1000000000000000000:ℚ) (6812308204445,6816035260023), powerIntervalFromScaled (812587719861432937/1000000000000000000:ℚ) (7391202823862,7394387209778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (87/128:ℚ) (4276420694633,4292964821677), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (103477030323/68526592000:ℚ) (24659073870197,24760910469342), powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912)⟩,⟨powerIntervalFromScaled (841834331848082697/1000000000000000000:ℚ) (7781862330765,7784643689280), powerIntervalFromScaled (885768342478131223/1000000000000000000:ℚ) (8380413165875,8382523316651)⟩⟩,
    ⟨⟨powerIntervalFromScaled (286890635161/205579776000:ℚ) (20747788100024,20817048961645), powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087)⟩,⟨powerIntervalFromScaled (450705754830782697/1000000000000000000:ℚ) (3132228411314,3137413686405), powerIntervalFromScaled (489614241595631223/1000000000000000000:ℚ) (3533742362205,3538984057887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (613321879687/411159552000:ℚ) (24007944679943,24104146733816), powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720)⟩,⟨powerIntervalFromScaled (776721412822682697/1000000000000000000:ℚ) (6920828685297,6924459172791), powerIntervalFromScaled (821404315358931223/1000000000000000000:ℚ) (7508304939655,7511371532083)⟩⟩]))

private theorem secondRRLRLRChecked : secondRRLRLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split secondRRLRLL secondRRLRLR

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRLRLLChecked secondRRLRLRChecked

private def secondRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105)⟩ ![
    ⟨⟨powerIntervalFromScaled (12981103543/8565824000:ℚ) (24853525539588,24957060277912), powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151)⟩,⟨powerIntervalFromScaled (169768549065942051/200000000000000000:ℚ) (7876409089877,7879088658115), powerIntervalFromScaled (893188839794269573/1000000000000000000:ℚ) (8482872957608,8484861987014)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36000753653/25697472000:ℚ) (20924852645108,20995519269087), powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638)⟩,⟨powerIntervalFromScaled (91195091176342051/200000000000000000:ℚ) (3185715407035,3190912240262), powerIntervalFromScaled (495265472142969573/1000000000000000000:ℚ) (3593310086602,3598554424869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76967072203/51394944000:ℚ) (24215431194357,24313420006720), powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206)⟩,⟨powerIntervalFromScaled (157006662161322051/200000000000000000:ℚ) (7028971415288,7032503260851), powerIntervalFromScaled (830151422999769573/1000000000000000000:ℚ) (7625052696342,7627999263623)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (89/128:ℚ) (4495687148587,4512053921105), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (20844125273/13705318400:ℚ) (25048807422791,25154054603151), powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902)⟩,⟨powerIntervalFromScaled (171153354580221309/200000000000000000:ℚ) (7970168148913,7972745179563), powerIntervalFromScaled (900525260831192597/1000000000000000000:ℚ) (8584554692494,8586421778915)⟩⟩,
    ⟨⟨powerIntervalFromScaled (289121423287/205579776000:ℚ) (21102735102793,21174820926638), powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237)⟩,⟨powerIntervalFromScaled (92231908180261309/200000000000000000:ℚ) (3238609567806,3243816572258), powerIntervalFromScaled (500831313664692597/1000000000000000000:ℚ) (3652281925673,3657527493884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (206050425187/137053184000:ℚ) (24423888261003,24523680435206), powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317)⟩,⟨powerIntervalFromScaled (158654971344461309/200000000000000000:ℚ) (7136716305420,7140147516277), powerIntervalFromScaled (838828735172692597/1000000000000000000:ℚ) (7741425249829,7744249645389)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (52296212193/34263296000:ℚ) (25244920083728,25351894048902), powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284)⟩,⟨powerIntervalFromScaled (862606115177298087/1000000000000000000:ℚ) (8063121179139,8065595003913), powerIntervalFromScaled (907777284368904853/1000000000000000000:ℚ) (8685439147112,8687183552635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5804736347/4111595520:ℚ) (21281436073986,21354954577237), powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843)⟩,⟨powerIntervalFromScaled (466257714203098087/1000000000000000000:ℚ) (3290892646957,3296108495069), powerIntervalFromScaled (506311448824804853/1000000000000000000:ℚ) (3710638813027,3715884262573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18251940397/12092928000:ℚ) (24633316601906,24734928792317), powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685)⟩,⟨powerIntervalFromScaled (801445766995098087/1000000000000000000:ℚ) (7244043547496,7247372211408), powerIntervalFromScaled (847435947509004853/1000000000000000000:ℚ) (7857402033238,7860102195082)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (104964222407/68526592000:ℚ) (25441864084698,25550579217284), powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710)⟩,⟨powerIntervalFromScaled (4346802378995519/5000000000000000:ℚ) (8155250118473,8157620147307), powerIntervalFromScaled (914944592430328529/1000000000000000000:ℚ) (8785507362979,8787128432616)⟩⟩,
    ⟨⟨powerIntervalFromScaled (291352211413/205579776000:ℚ) (21460956157722,21535920861843), powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445)⟩,⟨powerIntervalFromScaled (2356348415507519/5000000000000000:ℚ) (3342546782112,3347770204892), powerIntervalFromScaled (511705563503828529/1000000000000000000:ℚ) (3768362057341,3773606102881)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124596134287/82231910400:ℚ) (24843716936810,24947165848685), powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547)⟩,⟨powerIntervalFromScaled (4047728805051519/5000000000000000:ℚ) (7350933608271,7354157893000), powerIntervalFromScaled (855972758814028529/1000000000000000000:ℚ) (7972962751249,7975536701456)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (26334005107/17131648000:ℚ) (25639639986380,25750110708710), powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893)⟩,⟨powerIntervalFromScaled (109503695171257353/125000000000000000:ℚ) (8246537167855,8248802888098), powerIntervalFromScaled (922026870213565429/1000000000000000000:ℚ) (8884740642999,8886237803901)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73116901369/51394944000:ℚ) (21641295951170,21717720419445), powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079)⟩,⟨powerIntervalFromScaled (59524394731132353/125000000000000000:ℚ) (3393554486817,3398784273049), powerIntervalFromScaled (517013346732165429/1000000000000000000:ℚ) (3825433334446,3830674753130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (52116280781/34263296000:ℚ) (25055089983196,25160392372547), powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762)⟩,⟨powerIntervalFromScaled (102196820131457353/125000000000000000:ℚ) (7457367223863,7460485376627), powerIntervalFromScaled (864438871000465429/1000000000000000000:ℚ) (8088087374708,8090533218907)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (105707818449/68526592000:ℚ) (25838248347850,25950489121893), powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855)⟩,⟨powerIntervalFromScaled (110326635174596023/125000000000000000:ℚ) (8336964787789,8339125763383), powerIntervalFromScaled (929023806027390953/1000000000000000000:ℚ) (8983120548087,8984493308749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (293582999539/205579776000:ℚ) (21822456049654,21900353887079), powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842)⟩,⟨powerIntervalFromScaled (60129231447146023/125000000000000000:ℚ) (3443898642661,3449133638102), powerIntervalFromScaled (522234490626090953/1000000000000000000:ℚ) (3881834679878,3887072310548)⟩⟩,
    ⟨⟨powerIntervalFromScaled (627810067309/411159552000:ℚ) (25267436456294,25374609129762), powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825)⟩,⟨powerIntervalFromScaled (103191486530146023/125000000000000000:ℚ) (7563325394410,7566335741330), powerIntervalFromScaled (872833989024390953/1000000000000000000:ℚ) (8202756135468,8205072062310)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (10607961647/6852659200:ℚ) (26037689726586,26151715053855), powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839)⟩,⟨powerIntervalFromScaled (218873695454940771/250000000000000000:ℚ) (8239205316041,8241479467311), powerIntervalFromScaled (956227366618626843/1000000000000000000:ℚ) (9368822050455,9369692461127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147349196801/102789888000:ℚ) (22004437046661,22083821899842), powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511)⟩,⟨powerIntervalFromScaled (118042378456815771/250000000000000000:ℚ) (3351847245646,3357071910899), powerIntervalFromScaled (545882590385826843/1000000000000000000:ℚ) (4140504264950,4145709817384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (315112382623/205579776000:ℚ) (25480757069102,25589816883825), powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767)⟩,⟨powerIntervalFromScaled (204950379017840771/250000000000000000:ℚ) (7486973653512,7490061898021), powerIntervalFromScaled (902877023711426843/1000000000000000000:ℚ) (8617230077786,8619057612982)⟩⟩])

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (3338225391/2141456000:ℚ) (26439073757845,26556711853839), powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495)⟩,⟨powerIntervalFromScaled (887891418611943383/1000000000000000000:ℚ) (8409688031092,8411763755986), powerIntervalFromScaled (121245210561609049/125000000000000000:ℚ) (9565472812212,9566078341073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9279036929/6424368000:ℚ) (22370864101077,22453264091511), powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904)⟩,⟨powerIntervalFromScaled (481070452935143383/1000000000000000000:ℚ) (3444280346065,3449515376976), powerIntervalFromScaled (69507037879221549/125000000000000000:ℚ) (4253384496282,4258568746218)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3969088507/2569747200:ℚ) (25910323554758,26023208424767), powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721)⟩,⟨powerIntervalFromScaled (835016398303243383/1000000000000000000:ℚ) (7690229463434,7693107915007), powerIntervalFromScaled (114938550626934049/125000000000000000:ℚ) (8849413164009,8850954618688)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (53783404277/34263296000:ℚ) (26843796508444,26965105851495), powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315)⟩,⟨powerIntervalFromScaled (112492491462374653/125000000000000000:ℚ) (8576428181656,8578305077179), powerIntervalFromScaled (983350005264414823/1000000000000000000:ℚ) (9758397413521,9758737488135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (149579984927/102789888000:ℚ) (22740581826062,22826052036904), powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254)⟩,⟨powerIntervalFromScaled (61202307932599653/125000000000000000:ℚ) (3533786746837,3539028445018), powerIntervalFromScaled (565878903758314823/1000000000000000000:ℚ) (4363267721947,4368427134264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (106647259499/68526592000:ℚ) (26343795100062,26460573056721), powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266)⟩,⟨powerIntervalFromScaled (106242473857599653/125000000000000000:ℚ) (7891241111234,7893904564041), powerIntervalFromScaled (935851509359514823/1000000000000000000:ℚ) (9079447703310,9080697173651)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (27077601149/17131648000:ℚ) (27251862381769,27376901763315), powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778)⟩,⟨powerIntervalFromScaled (113954767299219023/125000000000000000:ℚ) (8739298806481,8740977031703), powerIntervalFromScaled (996389962233804101/1000000000000000000:ℚ) (9947458800705,9947533470307)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15069537899/10278988800:ℚ) (23113594904669,23202190748254), powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987)⟩,⟨powerIntervalFromScaled (62226423835469023/125000000000000000:ℚ) (3620247546884,3625492616718), powerIntervalFromScaled (575348055054704101/1000000000000000000:ℚ) (4470024888561,4475156393062)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161178238217/102789888000:ℚ) (26781177330150,26901916804266), powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715)⟩,⟨powerIntervalFromScaled (108071204153981523/125000000000000000:ℚ) (8089869570592,8092313413216), powerIntervalFromScaled (951904099827504101/1000000000000000000:ℚ) (9307186179853,9308138408664)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (3207470607/2015488000:ℚ) (27663275756618,27792104279778), powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674)⟩,⟨powerIntervalFromScaled (922983895709941411/1000000000000000000:ℚ) (8898176771215,8899657033313), powerIntervalFromScaled (1009079232064631581/1000000000000000000:ℚ) (10132333613015,10132523690978)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151810773053/102789888000:ℚ) (23489907991753,23581685207987), powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107)⟩,⟨powerIntervalFromScaled (505647119223441411/1000000000000000000:ℚ) (3703549062436,3708794596599), powerIntervalFromScaled (584461462407931581/1000000000000000000:ℚ) (4573531937893,4578632915186)⟩⟩,
    ⟨⟨powerIntervalFromScaled (324771174371/205579776000:ℚ) (27222475835876,27347245655715), powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604)⟩,⟨powerIntervalFromScaled (878903903635741411/1000000000000000000:ℚ) (8285979531061,8288199736826), powerIntervalFromScaled (967663981857631581/1000000000000000000:ℚ) (9532484719472,9533135086985)⟩⟩]))

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (2744939917/1713164800:ℚ) (28078040987506,28210718065674), powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413)⟩,⟨powerIntervalFromScaled (933975098907874201/1000000000000000000:ℚ) (9052942693254,9054226233375), powerIntervalFromScaled (510707766586820529/500000000000000000:ℚ) (10313008925215,10313462498732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38231541779/25697472000:ℚ) (23869525714342,23964540369107), powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594)⟩,⟨powerIntervalFromScaled (513123571591474201/1000000000000000000:ℚ) (3783582675982,3788826140615), powerIntervalFromScaled (296608436345870529/500000000000000000:ℚ) (4673669666297,4678737933338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27265489359/17131648000:ℚ) (27667696174271,27796565563604), powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163)⟩,⟨powerIntervalFromScaled (892940617584374201/1000000000000000000:ℚ) (8479439281527,8481432398647), powerIntervalFromScaled (491564500824320529/500000000000000000:ℚ) (9755202978651,9755547493129)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (55270596361/34263296000:ℚ) (28496162404963,28632747760413), powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339)⟩,⟨powerIntervalFromScaled (944609680118795951/1000000000000000000:ℚ) (9203480872986,9204569451913), powerIntervalFromScaled (258349156052747793/250000000000000000:ℚ) (10489434031498,10490149267868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154041561179/102789888000:ℚ) (24252452672010,24350761155594), powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778)⟩,⟨powerIntervalFromScaled (520238706823495951/1000000000000000000:ℚ) (3860244702423,3865483921977), powerIntervalFromScaled (150403018163722793/250000000000000000:ℚ) (4770323599087,4775357394412)⟩⟩,
    ⟨⟨powerIntervalFromScaled (65920114049/41115955200:ℚ) (28116843869003,28249882445163), powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790)⟩,⟨powerIntervalFromScaled (906677826522795951/1000000000000000000:ℚ) (8670120603117,8671883744679), powerIntervalFromScaled (249574261164022793/250000000000000000:ℚ) (9975204042221,9975239330389)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (27821197191/17131648000:ℚ) (28917644315829,29058197978339), powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585)⟩,⟨powerIntervalFromScaled (922316212945290937/1000000000000000000:ℚ) (8888802189552,8890294245238), powerIntervalFromScaled (272062700869150219/250000000000000000:ℚ) (11308994552631,11310979824863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77578477621/51394944000:ℚ) (24638693437236,24740352462778), powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542)⟩,⟨powerIntervalFromScaled (494421125085990937/1000000000000000000:ℚ) (3584390287350,3589634320062), powerIntervalFromScaled (162319894918075219/250000000000000000:ℚ) (5330698732473,5335479383473)⟩⟩,
    ⟨⟨powerIntervalFromScaled (166007634091/102789888000:ℚ) (28569924410811,28707202182790), powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408)⟩,⟨powerIntervalFromScaled (887544222443490937/1000000000000000000:ℚ) (8404898392531,8406979759755), powerIntervalFromScaled (264925082539725219/250000000000000000:ℚ) (10880025656402,10881335180861)⟩⟩])

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (7048248803/4282912000:ℚ) (29770706728406,29919378317585), powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142)⟩,⟨powerIntervalFromScaled (94038274721801549/100000000000000000:ℚ) (9143553207025,9144719820987), powerIntervalFromScaled (1111104593528661673/1000000000000000000:ℚ) (11656083353598,11658632454586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19673467921/12848736000:ℚ) (25421134546919,25529666079542), powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040)⟩,⟨powerIntervalFromScaled (50542552906931549/100000000000000000:ℚ) (3701185189465,3706430747544), powerIntervalFromScaled (664927025018461673/1000000000000000000:ℚ) (5518853470700,5523529843908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42105583007/25697472000:ℚ) (29487905836621,29633873584408), powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126)⟩,⟨powerIntervalFromScaled (91210265803951549/100000000000000000:ℚ) (8745785976393,8747456198542), powerIntervalFromScaled (1089337657527061673/1000000000000000000:ℚ) (11325426614886,11327438240483)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (28564793233/17131648000:ℚ) (30637262216918,30794295508142), powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442)⟩,⟨powerIntervalFromScaled (956981819332858111/1000000000000000000:ℚ) (9379591180664,9380447236599), powerIntervalFromScaled (1132505011556465943/1000000000000000000:ℚ) (11984055982516,11987151442618)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4694662691/3023232000:ℚ) (26216885094613,26332519823040), powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606)⟩,⟨powerIntervalFromScaled (514944107102358111/1000000000000000000:ℚ) (3803152116555,3808394706158), powerIntervalFromScaled (679101638472865943/1000000000000000000:ℚ) (5691053494971,5695626417453)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11389135331/6852659200:ℚ) (30421683735508,30576626148126), powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632)⟩,⟨powerIntervalFromScaled (935423971191858111/1000000000000000000:ℚ) (9073406427798,9074663673349), powerIntervalFromScaled (1117757024775465943/1000000000000000000:ℚ) (11757730527785,11760447566120)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (14468295627/8565824000:ℚ) (31517344411847,31682985592442), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (448177220592237231/500000000000000000:ℚ) (8526701146145,8528637825590), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8092465981/5139494400:ℚ) (27025980719964,27148951861606), powerIntervalFromScaled (649651937/401523000:ℚ) (28684347766078,28822701385702)⟩,⟨powerIntervalFromScaled (223609035998087231/500000000000000000:ℚ) (3096985251945,3102162201155), powerIntervalFromScaled (194039349897244103/250000000000000000:ℚ) (6913509602373,6917146679440)⟩⟩,
    ⟨⟨powerIntervalFromScaled (86625863951/51394944000:ℚ) (31371300891471,31535505724632), powerIntervalFromScaled (927505853/535364000:ℚ) (33318221687393,33501826753646)⟩,⟨powerIntervalFromScaled (440875044573437231/500000000000000000:ℚ) (8325093602236,8327268408461), powerIntervalFromScaled (311017484095844103/250000000000000000:ℚ) (13739029809522,13745258788908)⟩⟩])

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  by decide +kernel

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T22Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T22Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T22Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T22Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T22Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T22Pack4Fast.wy smallRowParametersB9T22Pack4Fast.wz smallRowParametersB9T22Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(2414697937/3212184000:ℚ),(649651937/803046000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7262174273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2819190273129/8000000000000:ℚ)):ℝ)*|v|^p+(((29631/200000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(371798021/535364000:ℚ),(371798021/535364000:ℚ),(2414697937/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((7333014273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3606134273129/8000000000000:ℚ)):ℝ)*|v|^p+(((9083/250000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T21Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T22Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
