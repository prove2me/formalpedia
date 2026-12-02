-- Prove2me | solution 1 for Hlawka310.small_row_band_9_packet_6_7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:00:09.036946+00:00
-- url     : https://prove2.me/submissions/296cfb7e-d0cf-444f-ab63-3b24cdd4fd7b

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

def smallRowParametersB9T6Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)]⟩,(5534009273129/8000000000000:ℚ),(3831921273129/8000000000000:ℚ),(2883/12500:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (67189706632134049/125000000000000000:ℚ) (4048409079723,4053628769607)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (559686231/4282912000:ℚ) (113671616939,116008545853), powerIntervalFromScaled (6508454567/25697472000:ℚ) (487407768951,494147465856)⟩,⟨powerIntervalFromScaled (119422765643890771/250000000000000000:ℚ) (3409093790172,3414325297115), powerIntervalFromScaled (357670008400147427/500000000000000000:ℚ) (6138749073043,6143018851943)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059), powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102)⟩,⟨powerIntervalFromScaled (112473019637740771/250000000000000000:ℚ) (3123995006991,3129178387845), powerIntervalFromScaled (350712767832547427/500000000000000000:ℚ) (5965591666414,5969984400843)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/1606092000:ℚ) (142875984143,145661837369), powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668)⟩,⟨powerIntervalFromScaled (117013027623590771/250000000000000000:ℚ) (3309356986514,3314575674033), powerIntervalFromScaled (356209790039947427/500000000000000000:ℚ) (6102277336994,6106573598563)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (6508454567/25697472000:ℚ) (487407768951,494147465856), powerIntervalFromScaled (1077816421/3426329600:ℚ) (785189434767,794323279365)⟩,⟨powerIntervalFromScaled (322692890436579513/500000000000000000:ℚ) (5284196181565,5289001159918), powerIntervalFromScaled (190231416991235317/250000000000000000:ℚ) (6716771992542,6720582026197)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260)⟩,⟨powerIntervalFromScaled (305128732641829513/500000000000000000:ℚ) (4870503698742,4875498821314), powerIntervalFromScaled (183337614890185317/250000000000000000:ℚ) (6365169917210,6369268455287)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/3212184:ℚ) (582956782896,590536986668), powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791)⟩,⟨powerIntervalFromScaled (315437186165279513/500000000000000000:ℚ) (5112020716440,5116910651926), powerIntervalFromScaled (187842691642610317/250000000000000000:ℚ) (6594270484112,6598184081942)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (1077816421/3426329600:ℚ) (785189434767,794323279365), powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697)⟩,⟨powerIntervalFromScaled (690525179583294803/1000000000000000000:ℚ) (5831033145814,5835516496030), powerIntervalFromScaled (803743265342596209/1000000000000000000:ℚ) (7274312172473,7277611505225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (768829369560296209/1000000000000000000:ℚ) (6818636347319,6822357838930)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/3212184000:ℚ) (929346629926,939437364791), powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912)⟩,⟨powerIntervalFromScaled (670068057961794803/1000000000000000000:ℚ) (5581117428178,5585757266583), powerIntervalFromScaled (789327545826696209/1000000000000000000:ℚ) (7085047486784,7088527247931)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (2414697937/6424368000:ℚ) (1161639261182,1173061976697), powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938)⟩,⟨powerIntervalFromScaled (185319899509566113/250000000000000000:ℚ) (6465663810286,6469682646176), powerIntervalFromScaled (15971689144829247/20000000000000000:ℚ) (7206402302050,7209767190153)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856)⟩,⟨powerIntervalFromScaled (173672505311616113/250000000000000000:ℚ) (5882332043182,5886781363203), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/1606092000:ℚ) (1365220186932,1377633192912), powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963)⟩,⟨powerIntervalFromScaled (179359301308941113/250000000000000000:ℚ) (6164981702542,6169232242668), powerIntervalFromScaled (15564527293329247/20000000000000000:ℚ) (6940370009975,6943982849918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (13928501391/34263296000:ℚ) (1380274797604,1392755254938), powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169)⟩,⟨powerIntervalFromScaled (749820984736118721/1000000000000000000:ℚ) (6574467759088,6578397795727), powerIntervalFromScaled (201677177835462687/250000000000000000:ℚ) (7313439177927,7316700329929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666)⟩,⟨powerIntervalFromScaled (699301885286418721/1000000000000000000:ℚ) (5939301031815,5943711813956), powerIntervalFromScaled (190073437770662687/250000000000000000:ℚ) (6708648504702,6712465505163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (561399637/1284873600:ℚ) (1617729062167,1631179182963), powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077)⟩,⟨powerIntervalFromScaled (722313520245318721/1000000000000000000:ℚ) (6226112323188,6230317415098), powerIntervalFromScaled (195740821221387687/250000000000000000:ℚ) (7001990021246,7005546700965)⟩⟩])

private theorem firstLRLLLChecked : firstLRLLL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def firstLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (22467920677/51394944000:ℚ) (1619621250755,1633078426169), powerIntervalFromScaled (31007339963/68526592000:ℚ) (1747156585658,1761066581224)⟩,⟨powerIntervalFromScaled (153422164854358619/200000000000000000:ℚ) (6796446550234,6800187515249), powerIntervalFromScaled (796841712402920011/1000000000000000000:ℚ) (7183506202709,7186892988149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666), powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970)⟩,⟨powerIntervalFromScaled (142921646259438619/200000000000000000:ℚ) (6129603808625,6133880257092), powerIntervalFromScaled (746477753727620011/1000000000000000000:ℚ) (6531812431445,6535777588685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507694311/3212184000:ℚ) (1893774827303,1908153071077), powerIntervalFromScaled (6239167681/12848736000:ℚ) (2040730963712,2055526553910)⟩,⟨powerIntervalFromScaled (147532965400638619/200000000000000000:ℚ) (6419789006244,6423844503639), powerIntervalFromScaled (769426354748120011/1000000000000000000:ℚ) (6826349903766,6830064601988)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (31007339963/68526592000:ℚ) (1747156585658,1761066581224), powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267)⟩,⟨powerIntervalFromScaled (191977026487009051/250000000000000000:ℚ) (6806738204025,6810470150057), powerIntervalFromScaled (797544232267496449/1000000000000000000:ℚ) (7192733127541,7196111101026)⟩⟩,
    ⟨⟨powerIntervalFromScaled (104792247793/205579776000:ℚ) (2270739363810,2286092510970), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106)⟩,⟨powerIntervalFromScaled (178352491491034051/250000000000000000:ℚ) (6114638088884,6118925409805), powerIntervalFromScaled (745185954452296449/1000000000000000000:ℚ) (6515354063626,6519332666103)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6239167681/12848736000:ℚ) (2040730963712,2055526553910), powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508)⟩,⟨powerIntervalFromScaled (184113090205984051/250000000000000000:ℚ) (6404424633813,6408492305694), powerIntervalFromScaled (768186794462096449/1000000000000000000:ℚ) (6810336786119,6814065573342)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732)⟩ ![
    ⟨⟨powerIntervalFromScaled (9617235707/20557977600:ℚ) (1879982115311,1894318580267), powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010)⟩,⟨powerIntervalFromScaled (767566688017240109/1000000000000000000:ℚ) (6802330437329,6806066248775), powerIntervalFromScaled (797110739472577007/1000000000000000000:ℚ) (7187039176642,7190422589992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106), powerIntervalFromScaled (22218584431/41115955200:ℚ) (2581981964311,2597922218977)⟩,⟨powerIntervalFromScaled (711061250520540109/1000000000000000000:ℚ) (6085337132184,6089645588838), powerIntervalFromScaled (742745383516777007/1000000000000000000:ℚ) (6484295146579,6488298960458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3223779059/6424368000:ℚ) (2193697252390,2208876031508), powerIntervalFromScaled (1331189711/2569747200:ℚ) (2352713321428,2368238930510)⟩,⟨powerIntervalFromScaled (734029579367240109/1000000000000000000:ℚ) (6373757742383,6377849557188), powerIntervalFromScaled (765739225764677007/1000000000000000000:ℚ) (6778752796217,6782509215087)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1264363867697,1276305015732), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (99322694251/205579776000:ℚ) (2018133201350,2032867844010), powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566)⟩,⟨powerIntervalFromScaled (191521916981079523/250000000000000000:ℚ) (6783246363821,6786998864197), powerIntervalFromScaled (99442805192465071/125000000000000000:ℚ) (7166451312520,7169854341396)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22218584431/41115955200:ℚ) (2581981964311,2597922218977), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148)⟩,⟨powerIntervalFromScaled (176890867216529523/250000000000000000:ℚ) (6041783093095,6046122595165), powerIntervalFromScaled (92394695655452571/125000000000000000:ℚ) (6438720829162,6442761253292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1331189711/2569747200:ℚ) (2352713321428,2368238930510), powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913)⟩,⟨powerIntervalFromScaled (182599297172404523/250000000000000000:ℚ) (6327866509656,6331994060226), powerIntervalFromScaled (95260553691490071/125000000000000000:ℚ) (6731676236456,6735473451683)⟩⟩]))

private theorem firstLRLLRChecked : firstLRLLR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split firstLRLLL firstLRLLR

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split firstLRLLLChecked firstLRLLRChecked

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (4269709643/8565824000:ℚ) (2161644290251,2176746917566), powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338)⟩,⟨powerIntervalFromScaled (748009056510778621/1000000000000000000:ℚ) (6551339081987,6555288210870), powerIntervalFromScaled (803897963960162577/1000000000000000000:ℚ) (7276351686384,7279649036333)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592)⟩,⟨powerIntervalFromScaled (685414013385378621/1000000000000000000:ℚ) (5768271109007,5772795219046), powerIntervalFromScaled (745481424738262577/1000000000000000000:ℚ) (6519117400122,6523092933454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (429021187/803046000:ℚ) (2517817786844,2533651709913), powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235)⟩,⟨powerIntervalFromScaled (707794292721078621/1000000000000000000:ℚ) (6044654265877,6048991735099), powerIntervalFromScaled (768280614300862577/1000000000000000000:ℚ) (6811548374534,6815276097624)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (3199226641/6046464000:ℚ) (2464879992158,2480620590338), powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590)⟩,⟨powerIntervalFromScaled (73828852020891873/100000000000000000:ℚ) (6427696940923,6431746151780), powerIntervalFromScaled (79393304550083903/100000000000000000:ℚ) (7145343190940,7148766243613)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801)⟩,⟨powerIntervalFromScaled (67157985728781873/100000000000000000:ℚ) (5599468714926,5604097596056), powerIntervalFromScaled (73141787349863903/100000000000000000:ℚ) (6340751228305,6344868793169)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3640559933/6424368000:ℚ) (2866441644003,2882768228235), powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433)⟩,⟨powerIntervalFromScaled (69325695802461873/100000000000000000:ℚ) (5864664924515,5869126036588), powerIntervalFromScaled (75377688031633903/100000000000000000:ℚ) (6625052170300,6628940047378)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (28768595039/51394944000:ℚ) (2789948345731,2806184232590), powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875)⟩,⟨powerIntervalFromScaled (171767389954669511/250000000000000000:ℚ) (5788576901529,5793087930192), powerIntervalFromScaled (795280839961815623/1000000000000000000:ℚ) (7163018934439,7166425225405)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (153003109614144511/250000000000000000:ℚ) (4890919326160,4895906205651), powerIntervalFromScaled (728621688751615623/1000000000000000000:ℚ) (6305472892867,6309617709653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (384895037/642436800:ℚ) (3239859538341,3256499854433), powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268)⟩,⟨powerIntervalFromScaled (157878900694844511/250000000000000000:ℚ) (5119590983067,5124477354712), powerIntervalFromScaled (750289720700815623/1000000000000000000:ℚ) (6580455180516,6584380255769)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1595946611/2569747200:ℚ) (3506561870938,3523304889875), powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813)⟩,⟨powerIntervalFromScaled (171678222228223787/500000000000000000:ℚ) (2107447242307,2112128298834), powerIntervalFromScaled (388516906453212769/500000000000000000:ℚ) (6924883681074,6928510512998)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (350979054643962769/500000000000000000:ℚ) (5972190595179,5976578773717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/1606092000:ℚ) (4062176368572,4078844460268), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (360736181571512769/500000000000000000:ℚ) (6215553892238,6219766895219)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (927505853/1070728000:ℚ) (7291258537957,7301735938813), powerIntervalFromScaled (14280407417/12848736000:ℚ) (12603106920176,12616428261562)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (226362053933276213/500000000000000000:ℚ) (3152680961526,3157870808774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (14280407417/12848736000:ℚ) (12603106920176,12616428261562), powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (775045764659815623/1000000000000000000:ℚ) (6899091256162,6902741282184)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (8010087416941113/250000000000000000:ℚ) (66583592372,67060798913), powerIntervalFromScaled (961281946973415623/1000000000000000000:ℚ) (9441045595651,9441819399703)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14448755601156,14473056732273), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (17512670911916113/250000000000000000:ℚ) (208067102000,209218374055), powerIntervalFromScaled (1057873255334415623/1000000000000000000:ℚ) (10852750941766,10854018308245)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (8715372299/6424368000:ℚ) (19501931139931,19561500901249), powerIntervalFromScaled (24291105191/17131648000:ℚ) (21483716340560,21558864894018)⟩,⟨powerIntervalFromScaled (502644491246094803/1000000000000000000:ℚ) (3671557987738,3676803662671), powerIntervalFromScaled (782768698221096209/1000000000000000000:ℚ) (6999455388229,7003014393273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164)⟩,⟨powerIntervalFromScaled (687430812291494803/1000000000000000000:ℚ) (5793010747705,5797518906497), powerIntervalFromScaled (978936969435696209/1000000000000000000:ℚ) (9694672562582,9695100924880)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642)⟩,⟨powerIntervalFromScaled (783240970124494803/1000000000000000000:ℚ) (7005607571850,7009160930490), powerIntervalFromScaled (1093387394083496209/1000000000000000000:ℚ) (11386719866515,11388830093029)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (24291105191/17131648000:ℚ) (21483716340560,21558864894018), powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415)⟩,⟨powerIntervalFromScaled (308904871432829513/500000000000000000:ℚ) (4958549350942,4963508059646), powerIntervalFromScaled (230136441650385317/250000000000000000:ℚ) (8863959289302,8865482530233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677)⟩,⟨powerIntervalFromScaled (406183293884679513/500000000000000000:ℚ) (7388273170599,7391460469775), powerIntervalFromScaled (281682672556935317/250000000000000000:ℚ) (11895281546477,11898227838874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4841941303/3212184000:ℚ) (24564042592267,24665051852642), powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992)⟩,⟨powerIntervalFromScaled (462921184018179513/500000000000000000:ℚ) (8938346071292,8939775639889), powerIntervalFromScaled (315095117264810317/250000000000000000:ℚ) (14001811916325,14008538750014)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (38011826377/25697472000:ℚ) (23570134159233,23662593217415), powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429)⟩,⟨powerIntervalFromScaled (732940360751682697/1000000000000000000:ℚ) (6359985761325,6364088350012), powerIntervalFromScaled (529343100218547427/500000000000000000:ℚ) (10864884007457,10866170115691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538)⟩,⟨powerIntervalFromScaled (937346741486882697/1000000000000000000:ℚ) (9100585806834,9101808027126), powerIntervalFromScaled (637484788223997427/500000000000000000:ℚ) (14238173674753,14245354335265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252516587/160609200:ℚ) (26938765346369,27060940241992), powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635)⟩,⟨powerIntervalFromScaled (1069803479465282697/1000000000000000000:ℚ) (11031231756668,11032776763164), powerIntervalFromScaled (714586688828847427/500000000000000000:ℚ) (16810400562788,16822864563702)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (15834797987/10278988800:ℚ) (25762029562501,25873590219429), powerIntervalFromScaled (9499901003/6046464000:ℚ) (26897787721355,27019588954528)⟩,⟨powerIntervalFromScaled (4506885117897019/5000000000000000:ℚ) (8596384586170,8598237373754), powerIntervalFromScaled (1079742274931969573/1000000000000000000:ℚ) (11180612814259,11182393369490)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538), powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300)⟩,⟨powerIntervalFromScaled (5578546691294019/5000000000000000:ℚ) (11726413110130,11729078272715), powerIntervalFromScaled (1301104742509169573/1000000000000000000:ℚ) (14664672820215,14672686513523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5258722177/3212184000:ℚ) (29433017581891,29578461991635), powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804)⟩,⟨powerIntervalFromScaled (6342379127592019/5000000000000000:ℚ) (14132814124207,14139791790367), powerIntervalFromScaled (1466097909959569573/1000000000000000000:ℚ) (17445828524007,17459688012494)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (9499901003/6046464000:ℚ) (26897787721355,27019588954528), powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767)⟩,⟨powerIntervalFromScaled (240376145324165771/250000000000000000:ℚ) (9444230753497,9445000278919), powerIntervalFromScaled (1146251031300965429/1000000000000000000:ℚ) (12196215107665,12199670853358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126)⟩,⟨powerIntervalFromScaled (295206936687515771/250000000000000000:ℚ) (12734990270254,12739384459022), powerIntervalFromScaled (1372712091436865429/1000000000000000000:ℚ) (15853150294866,15863577330369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10725834791/6424368000:ℚ) (30725256550736,30883145304804), powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789)⟩,⟨powerIntervalFromScaled (336062866058690771/250000000000000000:ℚ) (15377323600490,15386768563627), powerIntervalFromScaled (1548838451403165429/1000000000000000000:ℚ) (18896115763916,18913282440547)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (6860360593/4282912000:ℚ) (28060219600594,28192730732767), powerIntervalFromScaled (167798991413/102789888000:ℚ) (29249423294484,29393120638165)⟩,⟨powerIntervalFromScaled (127697780114249653/125000000000000000:ℚ) (10315457323726,10315914499213), powerIntervalFromScaled (151595395394984049/125000000000000000:ℚ) (13239024801958,13244326456653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016)⟩,⟨powerIntervalFromScaled (155739307438324653/125000000000000000:ℚ) (13768669178319,13774953954024), powerIntervalFromScaled (180542752868121549/125000000000000000:ℚ) (17070543214487,17083574444189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2733556307/1606092000:ℚ) (32047721323153,32218604933789), powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327)⟩,⟨powerIntervalFromScaled (177541551646237153/125000000000000000:ℚ) (16659354856708,16671492145682), powerIntervalFromScaled (203993381859509049/125000000000000000:ℚ) (20388751834496,20409488559372)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (167798991413/102789888000:ℚ) (29249423294484,29393120638165), powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163)⟩,⟨powerIntervalFromScaled (1081598649496541411/1000000000000000000:ℚ) (11208583816064,11210408795062), powerIntervalFromScaled (1279265750072304101/1000000000000000000:ℚ) (14308012326911,14315328159119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227)⟩,⟨powerIntervalFromScaled (1310957845860341411/1000000000000000000:ℚ) (14826483154311,14834817562506), powerIntervalFromScaled (1515981332478704101/1000000000000000000:ℚ) (18315864555022,18331688225462)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2228523133/1284873600:ℚ) (33400522614757,33584959555327), powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089)⟩,⟨powerIntervalFromScaled (1496708581523841411/1000000000000000000:ℚ) (17978153702641,17993207784420), powerIntervalFromScaled (1715412139264904101/1000000000000000000:ℚ) (21922980922234,21947550118249)⟩⟩])

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (85474664297/51394944000:ℚ) (30465495388427,30620862158163), powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189)⟩,⟨powerIntervalFromScaled (1141542978465195951/1000000000000000000:ℚ) (12123419016547,12126750541796), powerIntervalFromScaled (672873240425620529/500000000000000000:ℚ) (15402205486153,15411701287635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227), powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868)⟩,⟨powerIntervalFromScaled (1375946808794495951/1000000000000000000:ℚ) (15907516895791,15918057451728), powerIntervalFromScaled (793808717009570529/500000000000000000:ℚ) (19588175086229,19606976816248)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5675503051/3212184000:ℚ) (34783769444800,34982326050089), powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709)⟩,⟨powerIntervalFromScaled (1573370384102495951/1000000000000000000:ℚ) (19333015285372,19351210040071), powerIntervalFromScaled (899611356701620529/500000000000000000:ℚ) (23498092993213,23526756614184)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (2321328877/1370531840:ℚ) (31708531009853,31876057237189), powerIntervalFromScaled (351349668731/205579776000:ℚ) (32340189483966,32513981309616)⟩,⟨powerIntervalFromScaled (38561696138916393/31250000000000000:ℚ) (13577158315773,13583084189018), powerIntervalFromScaled (336927775669925219/250000000000000000:ℚ) (15434922221079,15444484956424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021)⟩,⟨powerIntervalFromScaled (23022502145603509/15625000000000000:ℚ) (17573054950191,17587197861781), powerIntervalFromScaled (398041662705050219/250000000000000000:ℚ) (19669869928506,19688867002323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11559396539/6424368000:ℚ) (36197569193172,36410819562709), powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795)⟩,⟨powerIntervalFromScaled (13147485115447067/7812500000000000:ℚ) (21320818121127,21343864197053), powerIntervalFromScaled (452497604749400219/250000000000000000:ℚ) (23702920286328,23732127667723)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (351349668731/205579776000:ℚ) (32340189483966,32513981309616), powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485)⟩,⟨powerIntervalFromScaled (1264570729758990937/1000000000000000000:ℚ) (14069572750405,14076429109330), powerIntervalFromScaled (1380227204270343821/1000000000000000000:ℚ) (15979547774579,15990239143980)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081)⟩,⟨powerIntervalFromScaled (1506574050793890937/1000000000000000000:ℚ) (18150778117587,18166224459694), powerIntervalFromScaled (1627271910329943821/1000000000000000000:ℚ) (20303848662859,20324378013742)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4665436703/2569747200:ℚ) (36915959533052,37136774472795), powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750)⟩,⟨powerIntervalFromScaled (1722147734667590937/1000000000000000000:ℚ) (22048301251574,22073190431245), powerIntervalFromScaled (1851401927396843821/1000000000000000000:ℚ) (24495817852975,24527153842528)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (44312500739/25697472000:ℚ) (32978623876514,33158806327485), powerIntervalFromScaled (119216781031/68526592000:ℚ) (33623845689473,33810544622092)⟩,⟨powerIntervalFromScaled (1295145254150202219/1000000000000000000:ℚ) (14567074198465,14574895679629), powerIntervalFromScaled (1412729504923661673/1000000000000000000:ℚ) (16529802284347,16541660910602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081), powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904)⟩,⟨powerIntervalFromScaled (1539690290909202219/1000000000000000000:ℚ) (18733993192225,18750782032442), powerIntervalFromScaled (1662367899904861673/1000000000000000000:ℚ) (20943905236388,20966010280543)⟩⟩,
    ⟨⟨powerIntervalFromScaled (367743343/200761500:ℚ) (37642027654490,37870553558750), powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291)⟩,⟨powerIntervalFromScaled (1761485631947802219/1000000000000000000:ℚ) (22784648583203,22811438295136), powerIntervalFromScaled (1892892117743561673/1000000000000000000:ℚ) (25298348097195,25331875950014)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (119216781031/68526592000:ℚ) (33623845689473,33810544622092), powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367)⟩,⟨powerIntervalFromScaled (132569664332471549/100000000000000000:ℚ) (15069560676157,15078381611214), powerIntervalFromScaled (1445216683265149447/1000000000000000000:ℚ) (17085581688795,17098645883358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975)⟩,⟨powerIntervalFromScaled (157278762120751549/100000000000000000:ℚ) (19322600477805,19340770559599), powerIntervalFromScaled (1697453266725949447/1000000000000000000:ℚ) (21589937436056,21613661260065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23743964389/12848736000:ℚ) (38375786542542,38612170750291), powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810)⟩,⟨powerIntervalFromScaled (180089072863161549/100000000000000000:ℚ) (23529786221749,23558533813080), powerIntervalFromScaled (1934459827409449447/1000000000000000000:ℚ) (26110436443886,26146219347590)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (180400340137/102789888000:ℚ) (34275866342320,34469208437367), powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266)⟩,⟨powerIntervalFromScaled (1356223715994078687/1000000000000000000:ℚ) (15576932613266,15586787028631), powerIntervalFromScaled (1477687445438865943/1000000000000000000:ℚ) (17646784250839,17661092013155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665)⟩,⟨powerIntervalFromScaled (1605864830710878687/1000000000000000000:ℚ) (19916502351395,19936092093901), powerIntervalFromScaled (1732526685978765943/1000000000000000000:ℚ) (22241845070008,22267230430246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11976177413/6424368000:ℚ) (39117249089463,39361639878810), powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921)⟩,⟨powerIntervalFromScaled (1840361990708378687/1000000000000000000:ℚ) (24283642221197,24314404956785), powerIntervalFromScaled (1976103920204365943/1000000000000000000:ℚ) (26932010213718,26970111287187)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (72790203491/41115955200:ℚ) (34934697173343,35134809931266), powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107)⟩,⟨powerIntervalFromScaled (1386725314975358111/1000000000000000000:ℚ) (16089092722930,16100014339530), powerIntervalFromScaled (755070262053965417/500000000000000000:ℚ) (18213310436727,18228899453662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665), powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465)⟩,⟨powerIntervalFromScaled (1638920733009258111/1000000000000000000:ℚ) (20515603163375,20536650661254), powerIntervalFromScaled (883793429921865417/500000000000000000:ℚ) (22899529872758,22926619194878)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24160745263/12848736000:ℚ) (39866428096179,40118974678921), powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972)⟩,⟨powerIntervalFromScaled (1879898407258958111/1000000000000000000:ℚ) (25046146484028,25078981545613), powerIntervalFromScaled (1008911642697215417/500000000000000000:ℚ) (27762998528565,27803480820756)⟩⟩]))

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (30591779553/17131648000:ℚ) (35600349440917,35807361177107), powerIntervalFromScaled (737353046453/411159552000:ℚ) (35935737110111,36146246707100)⟩,⟨powerIntervalFromScaled (1435334157985293717/1000000000000000000:ℚ) (16915907522316,16928600887211), powerIntervalFromScaled (377127982932194103/250000000000000000:ℚ) (18184747375912,18200271184711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388)⟩,⟨powerIntervalFromScaled (1690088017043393717/1000000000000000000:ℚ) (21453811930612,21477192333605), powerIntervalFromScaled (441815867489394103/250000000000000000:ℚ) (22893436167089,22920509576091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (243691357/128487360:ℚ) (40623336273718,40884188789972), powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708)⟩,⟨powerIntervalFromScaled (1937632841265393717/1000000000000000000:ℚ) (26172754730257,26208712190405), powerIntervalFromScaled (505215685847394103/250000000000000000:ℚ) (27823847787743,27864505856818)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (737353046453/411159552000:ℚ) (35935737110111,36146246707100), powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890)⟩,⟨powerIntervalFromScaled (72536953662835491/50000000000000000:ℚ) (17180626389770,17193899362823), powerIntervalFromScaled (1524547188797750117/1000000000000000000:ℚ) (18466590645321,18482760680495)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186)⟩,⟨powerIntervalFromScaled (85338684779755491/50000000000000000:ℚ) (21762583959436,21786745105775), powerIntervalFromScaled (1784605027827350117/1000000000000000000:ℚ) (23220920731588,23248852607413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48946661837/25697472000:ℚ) (41004692749508,41269754823708), powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514)⟩,⟨powerIntervalFromScaled (97881731859820491/50000000000000000:ℚ) (26566658410805,26603724105658), powerIntervalFromScaled (2041589348060150117/1000000000000000000:ℚ) (28239897389842,28281762393523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (370251691817/205579776000:ℚ) (36272834324757,36486874164890), powerIntervalFromScaled (49576914721/27410636800:ℚ) (36611642470228,36829245036419)⟩,⟨powerIntervalFromScaled (36653429935738139/25000000000000000:ℚ) (17446508529826,17460369529648), powerIntervalFromScaled (1540577111931134767/1000000000000000000:ℚ) (18749690208359,18766515543955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186), powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983)⟩,⟨powerIntervalFromScaled (43086340172075639/25000000000000000:ℚ) (22072623713748,22097575114854), powerIntervalFromScaled (1801942346387534767/1000000000000000000:ℚ) (23549774411065,23578574991979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24577526137/12848736000:ℚ) (41387986244613,41657295757514), powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164)⟩,⟨powerIntervalFromScaled (49441309735378139/25000000000000000:ℚ) (26962712179859,27000900584703), powerIntervalFromScaled (2062333935305634767/1000000000000000000:ℚ) (28658234840271,28701322259976)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (49576914721/27410636800:ℚ) (36611642470228,36829245036419), powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580)⟩,⟨powerIntervalFromScaled (370382098284058271/250000000000000000:ℚ) (17713542516536,17727999923187), powerIntervalFromScaled (778300776604313441/500000000000000000:ℚ) (19034034411089,19051524082222)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134)⟩,⟨powerIntervalFromScaled (435031902516183271/250000000000000000:ℚ) (22383919865949,22409670992366), powerIntervalFromScaled (909637637032013441/500000000000000000:ℚ) (23879985630140,23909665113209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49363442711/25697472000:ℚ) (41773218323247,42046813270164), powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750)⟩,⟨powerIntervalFromScaled (499421494609533271/250000000000000000:ℚ) (27360907873192,27400233452571), powerIntervalFromScaled (1041548188212813441/500000000000000000:ℚ) (29078851924031,29123177232081)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (186701014499/102789888000:ℚ) (36952162927130,37173360802580), powerIntervalFromScaled (749954395177/411159552000:ℚ) (37294397071342,37519222939255)⟩,⟨powerIntervalFromScaled (748456262171565417/500000000000000000:ℚ) (17981717040527,17996779195516), powerIntervalFromScaled (1572620366143375177/1000000000000000000:ℚ) (19319611714180,19337774717011)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252)⟩,⟨powerIntervalFromScaled (878397782828965417/500000000000000000:ℚ) (22696461191555,22723021472947), powerIntervalFromScaled (1836603660743075177/1000000000000000000:ℚ) (24211542915240,24242111456313)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12392958287/6424368000:ℚ) (42160390544260,42438309034750), powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720)⟩,⟨powerIntervalFromScaled (1008867643028065417/500000000000000000:ℚ) (27761237421983,27801714629659), powerIntervalFromScaled (2103876544089875177/1000000000000000000:ℚ) (29501740520179,29547319179737)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (749954395177/411159552000:ℚ) (37294397071342,37519222939255), powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355)⟩,⟨powerIntervalFromScaled (756144728164475261/500000000000000000:ℚ) (18251020906210,18266696112497), powerIntervalFromScaled (1588633405658126619/1000000000000000000:ℚ) (19606410690196,19625255981917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254)⟩,⟨powerIntervalFromScaled (886728667759325261/500000000000000000:ℚ) (23010236566974,23037615392133), powerIntervalFromScaled (1853927357748026619/1000000000000000000:ℚ) (24544434892443,24575902606136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9956044717/5139494400:ℚ) (42549504461181,42831784718720), powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927)⟩,⟨powerIntervalFromScaled (1018900097656425261/500000000000000000:ℚ) (28163692850611,28205336129518), powerIntervalFromScaled (2124674312315326619/1000000000000000000:ℚ) (29926892599676,29973740064686)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (7383379729/4030976000:ℚ) (37638346274049,37866832917355), powerIntervalFromScaled (756255069539/411159552000:ℚ) (37984011901775,38216192202856)⟩,⟨powerIntervalFromScaled (47739345489430287/31250000000000000:ℚ) (18521443029056,18537739551054), powerIntervalFromScaled (320928105612171943/200000000000000000:ℚ) (19894420020965,19913956519783)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383)⟩,⟨powerIntervalFromScaled (13985256115764603/7812500000000000:ℚ) (23325234967319,23353441684165), powerIntervalFromScaled (374249243562711943/200000000000000000:ℚ) (24878650285328,24911027245009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24994307011/12848736000:ℚ) (42940561622257,43227241983927), powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667)⟩,⟨powerIntervalFromScaled (64308768452580287/31250000000000000:ℚ) (28568266274478,28611090056683), powerIntervalFromScaled (429097911288391943/200000000000000000:ℚ) (30354300223261,30402431938393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756255069539/411159552000:ℚ) (37984011901775,38216192202856), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (771510595088637231/500000000000000000:ℚ) (18792972432984,18809898496564), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (903380886009937231/500000000000000000:ℚ) (23641445464311,23670489379905), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50197004459/25697472000:ℚ) (43333563570496,43624682486667), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1038988178524687231/500000000000000000:ℚ) (28974949897932,29018968604600), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T6Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T6Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/1606092000:ℚ) (85003313314,86865537137), powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65041346001496549/125000000000000000:ℚ) (3861239770663,3866478920761)⟩⟩]

private theorem secondLLLChecked : secondLLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) false)=true :=
  by decide +kernel

private def secondLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4253796047/12848736000:ℚ) (878649702736,888416475525), powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218)⟩,⟨powerIntervalFromScaled (90501270034840771/250000000000000000:ℚ) (2276221453588,2281026979638), powerIntervalFromScaled (319421104110297427/500000000000000000:ℚ) (5206336487919,5211180890354)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670)⟩,⟨powerIntervalFromScaled (97508597273540771/250000000000000000:ℚ) (2537417295180,2542380694668), powerIntervalFromScaled (330990168798947427/500000000000000000:ℚ) (5483264491634,5487961298899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/2141456000:ℚ) (964396965427,974704237357), powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569)⟩,⟨powerIntervalFromScaled (85955091826065771/250000000000000000:ℚ) (2111596188053,2116280529392), powerIntervalFromScaled (315133740975747427/500000000000000000:ℚ) (5104859098822,5109752391073)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (11290109653/25697472000:ℚ) (1637484012722,1651007290218), powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992)⟩,⟨powerIntervalFromScaled (255934991005229513/500000000000000000:ℚ) (3770125907171,3775369889874), powerIntervalFromScaled (161479510896960317/250000000000000000:ℚ) (5290545307003,5295346998114)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932)⟩,⟨powerIntervalFromScaled (270563932358229513/500000000000000000:ℚ) (4088076644278,4093290606843), powerIntervalFromScaled (168458303522760317/250000000000000000:ℚ) (5626856572234,5631468941281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5920919543/12848736000:ℚ) (1818709177729,1832854418569), powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786)⟩,⟨powerIntervalFromScaled (243740678565529513/500000000000000000:ℚ) (3511341628492,3516581961487), powerIntervalFromScaled (156948881771785317/250000000000000000:ℚ) (5075721307857,5080628109699)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (5072547373/10278988800:ℚ) (2114494604649,2129481267992), powerIntervalFromScaled (53507991289/102789888000:ℚ) (2378100261422,2393676621222)⟩,⟨powerIntervalFromScaled (568463715130794803/1000000000000000000:ℚ) (4392329092090,4397481272174), powerIntervalFromScaled (635795731625742527/1000000000000000000:ℚ) (5170211348004,5175073480611)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932), powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497)⟩,⟨powerIntervalFromScaled (598032675203294803/1000000000000000000:ℚ) (4729038168588,4734087033011), powerIntervalFromScaled (664970760004042527/1000000000000000000:ℚ) (5519382228706,5524058295849)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4441684257/8565824000:ℚ) (2357831575882,2373367516786), powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091)⟩,⟨powerIntervalFromScaled (540605652543894803/1000000000000000000:ℚ) (4082331287865,4087546114048), powerIntervalFromScaled (611462034502442527/1000000000000000000:ℚ) (4884513588218,4889503067203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (53507991289/102789888000:ℚ) (2378100261422,2393676621222), powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401)⟩,⟨powerIntervalFromScaled (288995816121597831/500000000000000000:ℚ) (4499973233470,4505096252907), powerIntervalFromScaled (644452182677096209/1000000000000000000:ℚ) (5273065477984,5277876193001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25190762251/51394944000:ℚ) (2083080273176,2097987020497), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (303831569999847831/500000000000000000:ℚ) (4840372964165,4845380029580), powerIntervalFromScaled (673954181501696209/1000000000000000000:ℚ) (5628328024517,5632939501047)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654901131/3023232000:ℚ) (2656203039387,2672257247091), powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946)⟩,⟨powerIntervalFromScaled (273207689544347831/500000000000000000:ℚ) (4146392055011,4151596603668), powerIntervalFromScaled (616641904880596209/1000000000000000000:ℚ) (4944902214986,4949866714694)⟩⟩])))

private theorem secondLLRChecked : secondLLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false) true)=true :=
  by decide +kernel

private def secondLL : SmallRowFastTree := .split secondLLL secondLLR

private theorem secondLLChecked : secondLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  SmallRowFastTree.check_split secondLLLChecked secondLLRChecked

private def secondLRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836)⟩ ![
    ⟨⟨powerIntervalFromScaled (3518156803/6424368000:ℚ) (2658682762003,2674740612401), powerIntervalFromScaled (23072707051/41115955200:ℚ) (2805394680362,2821649642522)⟩,⟨powerIntervalFromScaled (149597539819966113/250000000000000000:ℚ) (4733156397055,4738203781310), powerIntervalFromScaled (316475692387482809/500000000000000000:ℚ) (5136554329518,5141432657508)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (54831165557/102789888000:ℚ) (2509398228282,2525217650089)⟩,⟨powerIntervalFromScaled (157008339630791113/250000000000000000:ℚ) (5078522435739,5083427949181), powerIntervalFromScaled (331285817794482809/500000000000000000:ℚ) (5490400175815,5495092912295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/3212184000:ℚ) (2974064626474,2990503143946), powerIntervalFromScaled (60716279509/102789888000:ℚ) (3140367464313,3156944316033)⟩,⟨powerIntervalFromScaled (141215172982191113/250000000000000000:ℚ) (4351836449986,4356998631635), powerIntervalFromScaled (300706599163932809/500000000000000000:ℚ) (4768026795759,4773061442822)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2029550133678,2044315711836), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (23072707051/41115955200:ℚ) (2805394680362,2821649642522), powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886)⟩,⟨powerIntervalFromScaled (149967726300841529/250000000000000000:ℚ) (4750226600947,4755267795483), powerIntervalFromScaled (12684178306469247/20000000000000000:ℚ) (5151426129124,5156297339579)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54831165557/102789888000:ℚ) (2509398228282,2525217650089), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203)⟩,⟨powerIntervalFromScaled (157358009592916529/250000000000000000:ℚ) (5095005586386,5099903473744), powerIntervalFromScaled (13276171210629247/20000000000000000:ℚ) (5505336580757,5510020753540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60716279509/102789888000:ℚ) (3140367464313,3156944316033), powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647)⟩,⟨powerIntervalFromScaled (141081261556816529/250000000000000000:ℚ) (4345826631545,4350990251979), powerIntervalFromScaled (12014232738567247/20000000000000000:ℚ) (4759927219819,4764964857919)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112)⟩ ![
    ⟨⟨powerIntervalFromScaled (59073026407/102789888000:ℚ) (2956415169597,2972836562886), powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578)⟩,⟨powerIntervalFromScaled (600296748295218721/1000000000000000000:ℚ) (4755139332995,4760178729950), powerIntervalFromScaled (317205484648851351/500000000000000000:ℚ) (5153816915024,5158686975556)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203), powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337)⟩,⟨powerIntervalFromScaled (629721551019318721/1000000000000000000:ℚ) (5098419523598,5103315821963), powerIntervalFromScaled (331968055789001351/500000000000000000:ℚ) (5506877538299,5511560824296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10366582199/17131648000:ℚ) (3311617714227,3328295152647), powerIntervalFromScaled (63682706879/102789888000:ℚ) (3487839316962,3504578221265)⟩,⟨powerIntervalFromScaled (562671005226518721/1000000000000000000:ℚ) (4327285124215,4332453108913), powerIntervalFromScaled (299445357417351351/500000000000000000:ℚ) (4738924701685,4743970004126)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1752587269042,1766515581112), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (120928570373/205579776000:ℚ) (3111764817770,3128320790578), powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674)⟩,⟨powerIntervalFromScaled (74958708358272609/125000000000000000:ℚ) (4747905572032,4752947613321), powerIntervalFromScaled (158389927331312687/250000000000000000:ℚ) (5143746810342,5148621703710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19265864309/34263296000:ℚ) (2817802758381,2834072763337), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629)⟩,⟨powerIntervalFromScaled (78612922871335109/125000000000000000:ℚ) (5088773524434,5093674304056), powerIntervalFromScaled (165738978816037687/250000000000000000:ℚ) (5495039157316,5499729240252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63682706879/102789888000:ℚ) (3487839316962,3504578221265), powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517)⟩,⟨powerIntervalFromScaled (69987529835235109/125000000000000000:ℚ) (4296281068952,4301456098227), powerIntervalFromScaled (148988064851512687/250000000000000000:ℚ) (4705094023888,4710151392941)⟩⟩]))

private theorem secondLRLLLChecked : secondLRLLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) false)=true :=
  by decide +kernel

private def secondLRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884)⟩ ![
    ⟨⟨powerIntervalFromScaled (30927771983/51394944000:ℚ) (3271463828557,3288121375674), powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386)⟩,⟨powerIntervalFromScaled (119598356151118619/200000000000000000:ℚ) (4728567134822,4733616168217), powerIntervalFromScaled (631657454622720011/1000000000000000000:ℚ) (5121266138086,5126151718967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629), powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978)⟩,⟨powerIntervalFromScaled (125395835279278619/200000000000000000:ℚ) (5066110190062,5071021395867), powerIntervalFromScaled (660869770399820011/1000000000000000000:ℚ) (5469870220446,5474574633191)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16291480141/25697472000:ℚ) (3669055760744,3685815657517), powerIntervalFromScaled (22216378083/34263296000:ℚ) (3855290100077,3872029183229)⟩,⟨powerIntervalFromScaled (111202912814258619/200000000000000000:ℚ) (4252919449492,4258103796025), powerIntervalFromScaled (591898261404020011/1000000000000000000:ℚ) (4658544946769,4663618351911)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1497629335381,1510610504884), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (7440800323/12092928000:ℚ) (3435532037030,3452257016386), powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267)⟩,⟨powerIntervalFromScaled (148816339162009051/250000000000000000:ℚ) (4697196620184,4702256756265), powerIntervalFromScaled (628706687130296449/1000000000000000000:ℚ) (5086455383040,5091357235726)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60764020297/102789888000:ℚ) (3145802375275,3162383059978), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162)⟩,⟨powerIntervalFromScaled (155987683414634051/250000000000000000:ℚ) (5030505449151,5035432742911), powerIntervalFromScaled (657679653305796449/1000000000000000000:ℚ) (5431452197362,5436178164948)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22216378083/34263296000:ℚ) (3855290100077,3872029183229), powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324)⟩,⟨powerIntervalFromScaled (137753987910584051/250000000000000000:ℚ) (4197341407156,4202536774039), powerIntervalFromScaled (586730880825596449/1000000000000000000:ℚ) (4599422503947,4604515320655)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (2585522461/4111595520:ℚ) (3603988924452,3620746073267), powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615)⟩,⟨powerIntervalFromScaled (573767845556740109/1000000000000000000:ℚ) (4452153101649,4457289533588), powerIntervalFromScaled (79619608653690071/125000000000000000:ℚ) (5183970825164,5188826246888)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923)⟩,⟨powerIntervalFromScaled (601680295925940109/1000000000000000000:ℚ) (4771111590797,4776145093542), powerIntervalFromScaled (83204316838340071/125000000000000000:ℚ) (5527409244795,5532080656741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34066173967/51394944000:ℚ) (4046564973368,4063240123324), powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961)⟩,⟨powerIntervalFromScaled (524779706822140109/1000000000000000000:ℚ) (3909423001739,3914658353222), powerIntervalFromScaled (74087408042240071/125000000000000000:ℚ) (4667730768865,4672801061767)⟩⟩])

private theorem secondLRLLRChecked : secondLRLLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false) true)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split secondLRLLL secondLRLLR

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRLLLChecked secondLRLLRChecked

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (16855144771/25697472000:ℚ) (3954144974678,3970856268615), powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970)⟩,⟨powerIntervalFromScaled (562211857547578621/1000000000000000000:ℚ) (4322142568492,4327311743606), powerIntervalFromScaled (624647895517462577/1000000000000000000:ℚ) (5038694852527,5043618477607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101)⟩,⟨powerIntervalFromScaled (589123319734478621/1000000000000000000:ℚ) (4626766098521,4631850071275), powerIntervalFromScaled (652565205001362577/1000000000000000000:ℚ) (5370037252139,5374796872289)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2962448971/4282912000:ℚ) (4444324893089,4460737655961), powerIntervalFromScaled (37032601337/51394944000:ℚ) (4862508908779,4878471495578)⟩,⟨powerIntervalFromScaled (508223965986778621/1000000000000000000:ℚ) (3731072981368,3736318079172), powerIntervalFromScaled (575629903676362577/1000000000000000000:ℚ) (4473214886052,4478345500320)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (70203096643/102789888000:ℚ) (4322081260836,4338592579970), powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323)⟩,⟨powerIntervalFromScaled (54649784363561873/100000000000000000:ℚ) (4147303596118,4152507988306), powerIntervalFromScaled (60821291863303903/100000000000000000:ℚ) (4846753248650,4851757807367)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446)⟩,⟨powerIntervalFromScaled (57217695442331873/100000000000000000:ℚ) (4434183197390,4439324480779), powerIntervalFromScaled (63514048502673903/100000000000000000:ℚ) (5162451739439,5167317633635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37032601337/51394944000:ℚ) (4862508908779,4878471495578), powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769)⟩,⟨powerIntervalFromScaled (48724699819101873/100000000000000000:ℚ) (3508882985386,3514123156438), powerIntervalFromScaled (55417015383873903/100000000000000000:ℚ) (4232385341351,4237573880758)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (36492807101/51394944000:ℚ) (4707942211858,4724090998323), powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747)⟩,⟨powerIntervalFromScaled (121127589407869511/250000000000000000:ℚ) (3480213083085,3485451184064), powerIntervalFromScaled (603481453349115623/1000000000000000000:ℚ) (4791930050085,4796955755945)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (126754558513794511/250000000000000000:ℚ) (3718186316574,3723431654829), powerIntervalFromScaled (629186388641115623/1000000000000000000:ℚ) (5092109443542,5097008676334)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19257907511/25697472000:ℚ) (5301284712231,5316599452769), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796)⟩,⟨powerIntervalFromScaled (103483909706644511/250000000000000000:ℚ) (2767045490156,2772115837777), powerIntervalFromScaled (544147203311815623/1000000000000000000:ℚ) (4121344886877,4126553623041)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1963766233/2569747200:ℚ) (5533993572176,5548896911747), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (287145321391312769/500000000000000000:ℚ) (4458063327106,4463198140824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (298419224866062769/500000000000000000:ℚ) (4715288802233,4720342571407)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6241256349535,6254644099796), powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (251782182523362769/500000000000000000:ℚ) (3681349406906,3686595080774)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (896052074729/2500000000000:ℚ) (2243467772016,2248250580816)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10851060982189,10855108725311), powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1121767322427/2000000000000:ℚ) (4307277273807,4312449840941)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (15383866283/12848736000:ℚ) (14834371405554,14861108298916), powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512)⟩,⟨powerIntervalFromScaled (224128256099978621/1000000000000000000:ℚ) (1132191063078,1135710913834), powerIntervalFromScaled (616821595186115623/1000000000000000000:ℚ) (4947001274633,4951964887117)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (682510746124915623/1000000000000000000:ℚ) (5732715694326,5737262464458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/6424368000:ℚ) (16845574584566,16885736612135), powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331)⟩,⟨powerIntervalFromScaled (425248574001178621/1000000000000000000:ℚ) (2877884753296,2882996855234), powerIntervalFromScaled (863988996668015623/1000000000000000000:ℚ) (8081956848968,8084409574056)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (15788353/12092928:ℚ) (17931381068961,17979259206512), powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624)⟩,⟨powerIntervalFromScaled (96195117858058619/200000000000000000:ℚ) (3443291071982,3448526010839), powerIntervalFromScaled (88502201792140071/125000000000000000:ℚ) (6047432526742,6051768027049)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900), powerIntervalFromScaled (11861731081/8565824000:ℚ) (20399515379540,20466031560594)⟩,⟨powerIntervalFromScaled (109237334023318619/200000000000000000:ℚ) (4143864295737,4149069276798), powerIntervalFromScaled (98572364716765071/125000000000000000:ℚ) (7075261511218,7078750407398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/4282912000:ℚ) (20384534491686,20450933221331), powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618)⟩,⟨powerIntervalFromScaled (145258186312558619/200000000000000000:ℚ) (6276113863765,6280281145721), powerIntervalFromScaled (122420958429565071/125000000000000000:ℚ) (9700886136344,9701305916199)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (69883017809/51394944000:ℚ) (19600098153250,19660418526624), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (146296234714266113/250000000000000000:ℚ) (4581780713612,4586879113535), powerIntervalFromScaled (207935615885187687/250000000000000000:ℚ) (7646348953122,7649273350755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11861731081/8565824000:ℚ) (20399515379540,20466031560594), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (166281665371516113/250000000000000000:ℚ) (5521267214054,5525942189509), powerIntervalFromScaled (232083442975437687/250000000000000000:ℚ) (8973403287274,8974788403818)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37056471731/25697472000:ℚ) (22292168954040,22373919057618), powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630)⟩,⟨powerIntervalFromScaled (213598004734016113/250000000000000000:ℚ) (7951524786128,7954122331329), powerIntervalFromScaled (282127350316312687/250000000000000000:ℚ) (11922605468949,11925597573188)⟩⟩])))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202)⟩ ![
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590)⟩,⟨powerIntervalFromScaled (362532564260897831/500000000000000000:ℚ) (6260690467253,6264869472714), powerIntervalFromScaled (860546614278296209/1000000000000000000:ℚ) (8035095102342,8037600205921)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (25206675847/17131648000:ℚ) (23296945863226,23387088270347)⟩,⟨powerIntervalFromScaled (410437643177397831/500000000000000000:ℚ) (7501262111350,7504335862073), powerIntervalFromScaled (965591035853996209/1000000000000000000:ℚ) (9502754127563,9503444766852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/3212184000:ℚ) (24292874290238,24391532101630), powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810)⟩,⟨powerIntervalFromScaled (509686561253547831/500000000000000000:ℚ) (10283027255177,10283436788472), powerIntervalFromScaled (1170487988400296209/1000000000000000000:ℚ) (12573113985649,12577222728628)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2486896291617,2502676325202), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (29622717659/20557977600:ℚ) (22255198819581,22336644054590), powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885)⟩,⟨powerIntervalFromScaled (777971259211094803/1000000000000000000:ℚ) (6937056330537,6940672168549), powerIntervalFromScaled (918888892279142527/1000000000000000000:ℚ) (8840729784977,8842282096223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25206675847/17131648000:ℚ) (23296945863226,23387088270347), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170)⟩,⟨powerIntervalFromScaled (882145963575594803/1000000000000000000:ℚ) (8330538530238,8332706995790), powerIntervalFromScaled (1032680528007642527/1000000000000000000:ℚ) (10478863050910,10479562488908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4621328501/3023232000:ℚ) (25328347119228,25436057795810), powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990)⟩,⟨powerIntervalFromScaled (1085286089175794803/1000000000000000000:ℚ) (11264209196633,11266122816527), powerIntervalFromScaled (1242317008889642527/1000000000000000000:ℚ) (13710880782539,13717056855817)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (75448052927/51394944000:ℚ) (23181072759295,23270237001885), powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771)⟩,⟨powerIntervalFromScaled (830351650089813803/1000000000000000000:ℚ) (7627731734196,7630675517219), powerIntervalFromScaled (244189590809285317/250000000000000000:ℚ) (9663261479746,9663733141510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541)⟩,⟨powerIntervalFromScaled (943179678933913803/1000000000000000000:ℚ) (9183193186917,9184308245884), powerIntervalFromScaled (274898199553535317/250000000000000000:ℚ) (11480839707520,11483102259397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13340966367/8565824000:ℚ) (26387347235938,26504518167990), powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932)⟩,⟨powerIntervalFromScaled (1150979097754113803/1000000000000000000:ℚ) (12269457554160,12273038908752), powerIntervalFromScaled (328496684263310317/250000000000000000:ℚ) (14876335808336,14884769536659)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (153678623413/102789888000:ℚ) (24127488687199,24224719183771), powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940)⟩,⟨powerIntervalFromScaled (441093488764779513/500000000000000000:ℚ) (8331102707325,8333270515597), powerIntervalFromScaled (41365328374999339/40000000000000000:ℚ) (10500310943657,10501042451506)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263)⟩,⟨powerIntervalFromScaled (501979246802079513/500000000000000000:ℚ) (10057629852128,10057712323351), powerIntervalFromScaled (46652299412291339/40000000000000000:ℚ) (12507849211745,12511843710138)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81529011887/51394944000:ℚ) (27469958400653,27597002921932), powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229)⟩,⟨powerIntervalFromScaled (608216974437479513/500000000000000000:ℚ) (13297351154292,13302759611134), powerIntervalFromScaled (55419061816155339/40000000000000000:ℚ) (16068022855238,16078900103043)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981)⟩ ![
    ⟨⟨powerIntervalFromScaled (39115285243/25697472000:ℚ) (25094518045671,25200167080940), powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217)⟩,⟨powerIntervalFromScaled (956504059060437611/1000000000000000000:ℚ) (9372771134478,9373636283254), powerIntervalFromScaled (520452427807947427/500000000000000000:ℚ) (10600470481113,10601352578791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263), powerIntervalFromScaled (161622550877/102789888000:ℚ) (26943122477118,27065337120988)⟩,⟨powerIntervalFromScaled (1087510583892237611/1000000000000000000:ℚ) (11297807499093,11299774849307), powerIntervalFromScaled (588930445296497427/500000000000000000:ℚ) (12688475842998,12692787707383)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20753056393/12848736000:ℚ) (28576263125665,28713600441229), powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382)⟩,⟨powerIntervalFromScaled (1304678567059837611/1000000000000000000:ℚ) (14723298992266,14731428591686), powerIntervalFromScaled (699712027116197427/500000000000000000:ℚ) (16303841371657,16315217446091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3754296270566,3771051844981), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (18570870559/12092928000:ℚ) (25585784801733,25695776771217), powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064)⟩,⟨powerIntervalFromScaled (491292798368461281/500000000000000000:ℚ) (9747349878862,9747705301836), powerIntervalFromScaled (534303685635471373/500000000000000000:ℚ) (11013296509219,11014813428481)⟩⟩,
    ⟨⟨powerIntervalFromScaled (161622550877/102789888000:ℚ) (26943122477118,27065337120988), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501)⟩,⟨powerIntervalFromScaled (559159682137711281/500000000000000000:ℚ) (11766335542796,11769066855806), powerIntervalFromScaled (605209980007321373/500000000000000000:ℚ) (13201834781068,13207068528315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167507664829/102789888000:ℚ) (29138326027208,29280968757382), powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231)⟩,⟨powerIntervalFromScaled (668919859642211281/500000000000000000:ℚ) (15270754250583,15279982125061), powerIntervalFromScaled (717190773543821373/500000000000000000:ℚ) (16899580025639,16912237834121)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869)⟩ ![
    ⟨⟨powerIntervalFromScaled (159243658531/102789888000:ℚ) (26082231236783,26196656074064), powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925)⟩,⟨powerIntervalFromScaled (1008522792987008739/1000000000000000000:ℚ) (10124207652734,10124385987435), powerIntervalFromScaled (109617288193128327/100000000000000000:ℚ) (11428938522596,11431116939624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501), powerIntervalFromScaled (54862992749/34263296000:ℚ) (28037951512759,28170255366262)⟩,⟨powerIntervalFromScaled (1149057181882108739/1000000000000000000:ℚ) (12239668638173,12243198829933), powerIntervalFromScaled (124291699396498327/100000000000000000:ℚ) (13720513489104,13726707657767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28165146419/17131648000:ℚ) (29706342716074,29854397832231), powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192)⟩,⟨powerIntervalFromScaled (1370933940916108739/1000000000000000000:ℚ) (15823289316576,15833654114096), powerIntervalFromScaled (146928129345798327/100000000000000000:ℚ) (17500954851799,17514936983206)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/64:ℚ) (4169026536727,4185639055869), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (321269834621/205579776000:ℚ) (26583865993986,26702814245925), powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769)⟩,⟨powerIntervalFromScaled (1034313544226982697/1000000000000000000:ℚ) (10502974426180,10503709920961), powerIntervalFromScaled (1123599094356732937/1000000000000000000:ℚ) (11847222732035,11850088665835)⟩⟩,
    ⟨⟨powerIntervalFromScaled (54862992749/34263296000:ℚ) (28037951512759,28170255366262), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957)⟩,⟨powerIntervalFromScaled (1179722096104282697/1000000000000000000:ℚ) (12717649641343,12722013111052), powerIntervalFromScaled (1275349872475532937/1000000000000000000:ℚ) (14244351462590,14251544060410)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170474092199/102789888000:ℚ) (30280323173135,30433898361192), powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845)⟩,⟨powerIntervalFromScaled (1403959262141882697/1000000000000000000:ℚ) (16380751701533,16392291522526), powerIntervalFromScaled (1504121142964332937/1000000000000000000:ℚ) (18107809388137,18123157870577)⟩⟩]))

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (16202617609/10278988800:ℚ) (27090697655559,27214260478769), powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096)⟩,⟨powerIntervalFromScaled (211991159235581309/200000000000000000:ℚ) (10883840977382,10885156406903), powerIntervalFromScaled (1150883769588769573/1000000000000000000:ℚ) (12267979472994,12271558286524)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796)⟩,⟨powerIntervalFromScaled (242062442838921309/200000000000000000:ℚ) (13200125485531,13205356115271), powerIntervalFromScaled (1307716528358769573/1000000000000000000:ℚ) (14773192129416,14781420632359)⟩⟩,
    ⟨⟨powerIntervalFromScaled (42989326471/25697472000:ℚ) (30860277308560,31019480964845), powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100)⟩,⟨powerIntervalFromScaled (287382752295601309/200000000000000000:ℚ) (16942992361027,16955744758302), powerIntervalFromScaled (1538898998489169573/1000000000000000000:ℚ) (18719990531842,18736746831911)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377)⟩ ![
    ⟨⟨powerIntervalFromScaled (326834869739/205579776000:ℚ) (27602734743718,27731003901096), powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857)⟩,⟨powerIntervalFromScaled (1098387581176298087/1000000000000000000:ℚ) (11462540760185,11464773610049), powerIntervalFromScaled (1151855852026204853/1000000000000000000:ℚ) (12283054403456,12286659145182)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796), powerIntervalFromScaled (336594024919/205579776000:ℚ) (29439875574937,29585385347185)⟩,⟨powerIntervalFromScaled (1253765728604198087/1000000000000000000:ℚ) (13895053072939,13901576788545), powerIntervalFromScaled (1311257897359004853/1000000000000000000:ℚ) (14831419381148,14839763612979)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57813506523/34263296000:ℚ) (31446214962915,31611156190100), powerIntervalFromScaled (348364252823/205579776000:ℚ) (31741430666104,31909281811874)⟩,⟨powerIntervalFromScaled (1482735603095998087/1000000000000000000:ℚ) (17734540904743,17749045455522), powerIntervalFromScaled (1543647543827904853/1000000000000000000:ℚ) (18804069560040,18821021472237)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (91/128:ℚ) (4720947054959,4737081052377), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (656452257037/411159552000:ℚ) (27860707969782,27991364893857), powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910)⟩,⟨powerIntervalFromScaled (5556224321537519/5000000000000000:ℚ) (11658223801529,11660776425859), powerIntervalFromScaled (1165238879450328529/1000000000000000000:ℚ) (12491183496298,12495148899635)⟩⟩,
    ⟨⟨powerIntervalFromScaled (336594024919/205579776000:ℚ) (29439875574937,29585385347185), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765)⟩,⟨powerIntervalFromScaled (6345808124115019/5000000000000000:ℚ) (14143929499880,14150928528993), powerIntervalFromScaled (1327229103735828529/1000000000000000000:ℚ) (15094905370326,15103777357845)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348364252823/205579776000:ℚ) (31741430666104,31909281811874), powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336)⟩,⟨powerIntervalFromScaled (7496585669698519/5000000000000000:ℚ) (18023747592215,18038905049094), powerIntervalFromScaled (1560826972692928529/1000000000000000000:ℚ) (19109234479518,19126900866040)⟩⟩]))

private theorem secondRRLRRLChecked : secondRRLRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904)⟩ ![
    ⟨⟨powerIntervalFromScaled (164808693649/102789888000:ℚ) (28119985721608,28253053578910), powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897)⟩,⟨powerIntervalFromScaled (140508016861607353/125000000000000000:ℚ) (11854355599062,11857233442066), powerIntervalFromScaled (1178585066013965429/1000000000000000000:ℚ) (12699824571524,12704156499211)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765), powerIntervalFromScaled (339560452289/205579776000:ℚ) (30011064868158,30162044246794)⟩,⟨powerIntervalFromScaled (160567254216019853/125000000000000000:ℚ) (14393864421087,14401347086339), powerIntervalFromScaled (1343182382703665429/1000000000000000000:ℚ) (15359538355868,15368947015699)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87461866627/51394944000:ℚ) (32038145908252,32208934511336), powerIntervalFromScaled (117110226731/68526592000:ℚ) (32336361900331,32510115586633)⟩,⟨powerIntervalFromScaled (189485019194657353/125000000000000000:ℚ) (18314086503566,18329906098647), powerIntervalFromScaled (1577989516687565429/1000000000000000000:ℚ) (19415627805936,19434018555427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (93/128:ℚ) (4952227113463,4968071342904), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (132403458431/82231910400:ℚ) (28380569048007,28516071079897), powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674)⟩,⟨powerIntervalFromScaled (142105643926558523/125000000000000000:ℚ) (12050916934373,12054125361891), powerIntervalFromScaled (1191894152309290953/1000000000000000000:ℚ) (12908957888560,12913662122604)⟩⟩,
    ⟨⟨powerIntervalFromScaled (339560452289/205579776000:ℚ) (30011064868158,30162044246794), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855)⟩,⟨powerIntervalFromScaled (162486841678446023/125000000000000000:ℚ) (14644840011299,14652814570198), powerIntervalFromScaled (1359117495827390953/1000000000000000000:ℚ) (15625300137817,15635254320381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117110226731/68526592000:ℚ) (32336361900331,32510115586633), powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517)⟩,⟨powerIntervalFromScaled (191553054580608523/125000000000000000:ℚ) (18605540109312,18622031005859), powerIntervalFromScaled (1595134933793590953/1000000000000000000:ℚ) (19723231606167,19742356537381)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616)⟩ ![
    ⟨⟨powerIntervalFromScaled (332399904857/205579776000:ℚ) (28642458994212,28780418516674), powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336)⟩,⟨powerIntervalFromScaled (143698459374086287/125000000000000000:ℚ) (12247888804920,12251433104577), powerIntervalFromScaled (1205165881768326843/1000000000000000000:ℚ) (13118563919562,13123646161363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855), powerIntervalFromScaled (114175626553/68526592000:ℚ) (30588223212373,30744780261894)⟩,⟨powerIntervalFromScaled (164403938073923787/125000000000000000:ℚ) (14896838648247,14905313293203), powerIntervalFromScaled (1375034207424126843/1000000000000000000:ℚ) (15892172715814,15902681205315)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176406946939/102789888000:ℚ) (32636079849166,32812826331517), powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377)⟩,⟨powerIntervalFromScaled (193618720061011287/125000000000000000:ℚ) (18898091056450,18915262348921), powerIntervalFromScaled (1612262984772426843/1000000000000000000:ℚ) (20032028121278,20051896983074)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (95/128:ℚ) (5189553558348,5205049476616), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (667582327273/411159552000:ℚ) (28905656601904,29046097005336), powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247)⟩,⟨powerIntervalFromScaled (290572867337890771/250000000000000000:ℚ) (12445252418712,12449137800076), powerIntervalFromScaled (304600000150838597/250000000000000000:ℚ) (13328623344258,13334089214733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (114175626553/68526592000:ℚ) (30588223212373,30744780261894), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256)⟩,⟨powerIntervalFromScaled (332637032599615771/250000000000000000:ℚ) (15149842907222,15158825765569), powerIntervalFromScaled (347733071126063597/250000000000000000:ℚ) (16160138283809,16171209798227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354297107563/205579776000:ℚ) (32937300957458,33117068035377), powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273)⟩,⟨powerIntervalFromScaled (391363976226740771/250000000000000000:ℚ) (19191722164234,19209582878312), powerIntervalFromScaled (407343358276488597/250000000000000000:ℚ) (20341999762413,20362622233753)⟩⟩]))

private theorem secondRRLRRRChecked : secondRRLRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split secondRRLRRL secondRRLRRR

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRLRRLChecked secondRRLRRRChecked

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083)⟩ ![
    ⟨⟨powerIntervalFromScaled (20948901401/12848736000:ℚ) (29170162909236,29313107658247), powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070)⟩,⟨powerIntervalFromScaled (1174956300744481173/1000000000000000000:ℚ) (12642989189189,12647220783935), powerIntervalFromScaled (153949532218796549/125000000000000000:ℚ) (13539117045012,13544972084732)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256), powerIntervalFromScaled (345493307029/205579776000:ℚ) (31171360480570,31333603973717)⟩,⟨powerIntervalFromScaled (1345844396482881173/1000000000000000000:ℚ) (15403835555832,15413334689858), powerIntervalFromScaled (175851437089384049/125000000000000000:ℚ) (16429179225006,16440822416099)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/2141456000:ℚ) (33240026423822,33422841983273), powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970)⟩,⟨powerIntervalFromScaled (1581942652203081173/1000000000000000000:ℚ) (19486416420111,19504975512735), powerIntervalFromScaled (205808255617546549/125000000000000000:ℚ) (20653129106845,20674514796798)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (97/128:ℚ) (5432952176275,5448039711083), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (673147362391/411159552000:ℚ) (29435978950865,29581451584070), powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789)⟩,⟨powerIntervalFromScaled (1187581937913943383/1000000000000000000:ℚ) (12841080730348,12845663592429), powerIntervalFromScaled (49790176192501781/40000000000000000:ℚ) (13750026102074,13756275771402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (345493307029/205579776000:ℚ) (31171360480570,31333603973717), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525)⟩,⟨powerIntervalFromScaled (1361120090884443383/1000000000000000000:ℚ) (15658799549019,15668822955999), powerIntervalFromScaled (56906864651445781/40000000000000000:ℚ) (16699278107021,16711501560322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357263534933/205579776000:ℚ) (33544257442816,33730149455970), powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966)⟩,⟨powerIntervalFromScaled (1598409787109043383/1000000000000000000:ℚ) (19782156975817,19801423335228), powerIntervalFromScaled (66541623561209781/40000000000000000:ℚ) (20965398894152,20987557341898)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631)⟩ ![
    ⟨⟨powerIntervalFromScaled (13518597599/8223191040:ℚ) (29703105757974,29851129887789), powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744)⟩,⟨powerIntervalFromScaled (1200168152038525761/1000000000000000000:ℚ) (13039508852035,13044447957849), powerIntervalFromScaled (1257874196007314823/1000000000000000000:ℚ) (13961331789039,13967981468273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525), powerIntervalFromScaled (348459734399/205579776000:ℚ) (31760486476722,31928525890432)⟩,⟨powerIntervalFromScaled (1376375003998125761/1000000000000000000:ℚ) (15914718024235,15925273636468), powerIntervalFromScaled (1438512417976114823/1000000000000000000:ℚ) (16970417677213,16983229912043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179373374309/102789888000:ℚ) (33849995204969,34038991729966), powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529)⟩,⟨powerIntervalFromScaled (1614857096738025761/1000000000000000000:ℚ) (20078927143596,20098909589375), powerIntervalFromScaled (1680596836685814823/1000000000000000000:ℚ) (21278792022551,21301732697392)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/128:ℚ) (5682448323138,5697065893631), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (39924258677/24185856000:ℚ) (29971544358297,30122143670744), powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652)⟩,⟨powerIntervalFromScaled (151589339585537153/125000000000000000:ℚ) (13238255555436,13243555804005), powerIntervalFromScaled (635477694056625439/500000000000000000:ℚ) (14173015568464,14180070557984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (348459734399/205579776000:ℚ) (31760486476722,31928525890432), powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727)⟩,⟨powerIntervalFromScaled (173951116065849653/125000000000000000:ℚ) (16171574296837,16182669981688), powerIntervalFromScaled (727166839510375439/500000000000000000:ℚ) (17242580858214,17255990327685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120076654101/68526592000:ℚ) (34157240896815,34349370077529), powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724)⟩,⟨powerIntervalFromScaled (203910546317012153/125000000000000000:ℚ) (20376710392583,20397417675695), powerIntervalFromScaled (848817280860225439/500000000000000000:ℚ) (21593291545350,21617023846725)⟩⟩]))

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920)⟩ ![
    ⟨⟨powerIntervalFromScaled (170373728767/102789888000:ℚ) (30241295776151,30394494030652), powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016)⟩,⟨powerIntervalFromScaled (15405963097924819/12500000000000000:ℚ) (13553203193753,13559084444341), powerIntervalFromScaled (1270296611157604101/1000000000000000000:ℚ) (14162331258349,14169365681767)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727), powerIntervalFromScaled (701369109853/411159552000:ℚ) (32206266935907,32378725555650)⟩,⟨powerIntervalFromScaled (17675966243878569/12500000000000000:ℚ) (16552745473655,16564653344372), powerIntervalFromScaled (1455052089821004101/1000000000000000000:ℚ) (17254971309091,17268408115107)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90428293997/51394944000:ℚ) (34465995700919,34661285766724), powerIntervalFromScaled (241636521887/137053184000:ℚ) (34620939388543,34817820509562)⟩,⟨powerIntervalFromScaled (20686838003884819/12500000000000000:ℚ) (20808051735185,20829819966231), powerIntervalFromScaled (1698961585212204101/1000000000000000000:ℚ) (21617847548830,21641641937139)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (201/256:ℚ) (5873586955385,5887810743920), powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530)⟩ ![
    ⟨⟨powerIntervalFromScaled (273154469539/164463820800:ℚ) (30376664110820,30531170769016), powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635)⟩,⟨powerIntervalFromScaled (123875824122518843/100000000000000000:ℚ) (13653788570575,13659857592912), powerIntervalFromScaled (255353935758337787/200000000000000000:ℚ) (14267423162072,14274660375073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (701369109853/411159552000:ℚ) (32206266935907,32378725555650), powerIntervalFromScaled (117142053923/68526592000:ℚ) (32355610936851,32529556448274)⟩,⟨powerIntervalFromScaled (142171852373388843/100000000000000000:ℚ) (16683008042834,16695196364784), powerIntervalFromScaled (292581423491117787/200000000000000000:ℚ) (17390628466410,17404365397561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241636521887/137053184000:ℚ) (34620939388543,34817820509562), powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446)⟩,⟨powerIntervalFromScaled (166318576899748843/100000000000000000:ℚ) (20958894840677,20981037124988), powerIntervalFromScaled (341485095754557787/200000000000000000:ℚ) (21774673301111,21798865143945)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (101/128:ℚ) (5938066939925,5952151476530), powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424)⟩ ![
    ⟨⟨powerIntervalFromScaled (684277432627/411159552000:ℚ) (30512361032453,30668182061635), powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716)⟩,⟨powerIntervalFromScaled (77814338966800059/62500000000000000:ℚ) (13754445174407,13760703161930), powerIntervalFromScaled (51329317348927907/40000000000000000:ℚ) (14372597666702,14380038936711)⟩⟩,
    ⟨⟨powerIntervalFromScaled (117142053923/68526592000:ℚ) (32355610936851,32529556448274), powerIntervalFromScaled (704335537223/411159552000:ℚ) (32505330446434,32680769779147)⟩,⟨powerIntervalFromScaled (89334650869287559/62500000000000000:ℚ) (16813497971329,16825968692307), powerIntervalFromScaled (58830284286651907/40000000000000000:ℚ) (17526529798976,17540568912912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363196389673/205579776000:ℚ) (34776260795911,34974740061446), powerIntervalFromScaled (727875993031/411159552000:ℚ) (34931960069741,35132044579714)⟩,⟨powerIntervalFromScaled (104463712488412559/62500000000000000:ℚ) (21109984320185,21132502825504), powerIntervalFromScaled (68635383488919907/40000000000000000:ℚ) (21931763855495,21956355443875)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (203/256:ℚ) (6002931114535,6016872365424), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (1371337382813/822319104000:ℚ) (30648386668136,30805528044716), powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247)⟩,⟨powerIntervalFromScaled (156411320878806523/125000000000000000:ℚ) (13855170818929,13861618955427), powerIntervalFromScaled (257937269313940517/200000000000000000:ℚ) (14477852528112,14485499112665)⟩⟩,
    ⟨⟨powerIntervalFromScaled (704335537223/411159552000:ℚ) (32505330446434,32680769779147), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543)⟩,⟨powerIntervalFromScaled (179623118107531523/125000000000000000:ℚ) (16944213233263,16956968292932), powerIntervalFromScaled (295720406419860517/200000000000000000:ℚ) (17662673238659,17677016584793)⟩⟩,
    ⟨⟨powerIntervalFromScaled (727875993031/411159552000:ℚ) (34931960069741,35132044579714), powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451)⟩,⟨powerIntervalFromScaled (209955988398869023/125000000000000000:ℚ) (21261318159394,21284215044875), powerIntervalFromScaled (344867776658020517/200000000000000000:ℚ) (22089117153668,22114110769916)⟩⟩]))

private theorem secondRRRLLRLChecked : secondRRRLLRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRRLLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087)⟩ ![
    ⟨⟨powerIntervalFromScaled (343529975093/205579776000:ℚ) (30784741144751,30943208854247), powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994)⟩,⟨powerIntervalFromScaled (1257541644516067097/1000000000000000000:ℚ) (13955963328806,13962602788435), powerIntervalFromScaled (1296129888096631581/1000000000000000000:ℚ) (14583185513070,14591038659829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543), powerIntervalFromScaled (235767321531/137053184000:ℚ) (32805896592995,32984344400465)⟩,⟨powerIntervalFromScaled (1444610091549967097/1000000000000000000:ℚ) (17075151812881,17088193142780), powerIntervalFromScaled (1486441865543731581/1000000000000000000:ℚ) (17799056727355,17813706346863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3575290229/2015488000:ℚ) (35088037356510,35289734221451), powerIntervalFromScaled (730842420401/411159552000:ℚ) (35244492802451,35447809143485)⟩,⟨powerIntervalFromScaled (1687871265691967097/1000000000000000000:ℚ) (21412894353013,21436171769226), powerIntervalFromScaled (1732788339845731581/1000000000000000000:ℚ) (22246731146251,22272129063997)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (205/256:ℚ) (6133813551017,6147456038087), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (1376902417931/822319104000:ℚ) (30921424588967,31081224625994), powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503)⟩,⟨powerIntervalFromScaled (1263782628668936613/1000000000000000000:ℚ) (14056820539550,14063652486840), powerIntervalFromScaled (1302563529215663927/1000000000000000000:ℚ) (14688594399126,14696655345886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235767321531/137053184000:ℚ) (32805896592995,32984344400465), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644)⟩,⟨powerIntervalFromScaled (1452229829071736613/1000000000000000000:ℚ) (17206311704418,17219641227959), powerIntervalFromScaled (1494276580929763927/1000000000000000000:ℚ) (17935678216852,17950636142675)⟩⟩,
    ⟨⟨powerIntervalFromScaled (730842420401/411159552000:ℚ) (35244492802451,35447809143485), powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388)⟩,⟨powerIntervalFromScaled (1696089450017336613/1000000000000000000:ℚ) (21564710904658,21588370993593), powerIntervalFromScaled (1741232929904163927/1000000000000000000:ℚ) (22404603792708,22430408276887)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804)⟩ ![
    ⟨⟨powerIntervalFromScaled (137968493549/82231910400:ℚ) (31058437127247,31219575495503), powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101)⟩,⟨powerIntervalFromScaled (317503373092350681/250000000000000000:ℚ) (14157740297417,14164765887288), powerIntervalFromScaled (261797448196740509/200000000000000000:ℚ) (14794076974502,14802346949200)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644), powerIntervalFromScaled (710268391963/411159552000:ℚ) (33107966575983,33289450706544)⟩,⟨powerIntervalFromScaled (364961033162925681/250000000000000000:ℚ) (17337690911983,17351310544462), powerIntervalFromScaled (300421230365600509/200000000000000000:ℚ) (18072535668732,18087803925578)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366162817043/205579776000:ℚ) (35401326553558,35606269502388), powerIntervalFromScaled (244602949257/137053184000:ℚ) (35558538755585,35765115454478)⟩,⟨powerIntervalFromScaled (426075608750125681/250000000000000000:ℚ) (21716765826776,21740810721844), powerIntervalFromScaled (349934525324280509/200000000000000000:ℚ) (22562733061256,22588946368114)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (207/256:ℚ) (6266237284081,6279564599804), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (1382467453049/822319104000:ℚ) (31195778885849,31358261598101), powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898)⟩,⟨powerIntervalFromScaled (1276234208633041411/1000000000000000000:ℚ) (14258720459288,14265940837061), powerIntervalFromScaled (1315400994601269711/1000000000000000000:ℚ) (14899631037978,14908111258709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (710268391963/411159552000:ℚ) (33107966575983,33289450706544), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359)⟩,⟨powerIntervalFromScaled (1467452977646441411/1000000000000000000:ℚ) (17469287449445,17483199098038), powerIntervalFromScaled (1509930551947369711/1000000000000000000:ℚ) (18209627054245,18225207658590)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244602949257/137053184000:ℚ) (35558538755585,35765115454478), powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823)⟩,⟨powerIntervalFromScaled (1712510195606641411/1000000000000000000:ℚ) (21869057140536,21893488966577), powerIntervalFromScaled (1758107403293769711/1000000000000000000:ℚ) (22721116928775,22747741305867)⟩⟩]))

private theorem secondRRRLLRRChecked : secondRRRLLRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split secondRRRLLRL secondRRRLLRR

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLLRLChecked secondRRRLLRRChecked

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131)⟩ ![
    ⟨⟨powerIntervalFromScaled (86578123163/51394944000:ℚ) (31333449990822,31497283068898), powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785)⟩,⟨powerIntervalFromScaled (1282444750609473261/1000000000000000000:ℚ) (14359758892560,14367175193968), powerIntervalFromScaled (660902380705420529/500000000000000000:ℚ) (15005254398779,15013946073801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359), powerIntervalFromScaled (713234819333/411159552000:ℚ) (33411541591717,33596089980016)⟩,⟨powerIntervalFromScaled (1475056339541773261/1000000000000000000:ℚ) (17601099340313,17615304904086), powerIntervalFromScaled (758874877566970529/500000000000000000:ℚ) (18346950354198,18362845314288)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45955753841/25697472000:ℚ) (35716129554045,35924347155823), powerIntervalFromScaled (736775275141/411159552000:ℚ) (35874099094216,36083964762235)⟩,⟨powerIntervalFromScaled (1720712706931773261/1000000000000000000:ℚ) (22021582875746,22046403749028), powerIntervalFromScaled (883268616677920529/500000000000000000:ℚ) (22879753380703,22906791066900)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (209/256:ℚ) (6400205309506,6413200866131), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (1388032488167/822319104000:ℚ) (31471450568012,31636640042785), powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438)⟩,⟨powerIntervalFromScaled (322161272895317983/250000000000000000:ℚ) (14460853475039,14468466826241), powerIntervalFromScaled (664099256448058943/500000000000000000:ℚ) (15110944876479,15119849204227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (713234819333/411159552000:ℚ) (33411541591717,33596089980016), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177)⟩,⟨powerIntervalFromScaled (370663548487942983/250000000000000000:ℚ) (17733124617634,17747625987545), powerIntervalFromScaled (762781867685008943/500000000000000000:ℚ) (18484503558851,18500714874708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736775275141/411159552000:ℚ) (35874099094216,36083964762235), powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276)⟩,⟨powerIntervalFromScaled (432227486050417983/250000000000000000:ℚ) (22174341070764,22199553098992), powerIntervalFromScaled (887481045189958943/500000000000000000:ℚ) (23038640410965,23066093636451)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675)⟩ ![
    ⟨⟨powerIntervalFromScaled (695407502863/411159552000:ℚ) (31609780743058,31776332654438), powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316)⟩,⟨powerIntervalFromScaled (51793408198488437/40000000000000000:ℚ) (14562002094825,14569813612416), powerIntervalFromScaled (266916444136072233/200000000000000000:ℚ) (15216700300885,15225818469983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177), powerIntervalFromScaled (238733748901/137053184000:ℚ) (33716622832479,33904263499236)⟩,⟨powerIntervalFromScaled (59609860664692437/40000000000000000:ℚ) (17865361323881,17880160382779), powerIntervalFromScaled (306674493354472233/200000000000000000:ℚ) (18622284667807,18638814331225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123043081471/68526592000:ℚ) (36032447521138,36243968429276), powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259)⟩,⟨powerIntervalFromScaled (69484075310808437/40000000000000000:ℚ) (22327329772407,22352935054722), powerIntervalFromScaled (356676389614932233/200000000000000000:ℚ) (23197776021884,23225647008160)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (211/256:ℚ) (6535720600001,6548367630675), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (278719504657/164463820800:ℚ) (31748440641398,31916361038316), powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663)⟩,⟨powerIntervalFromScaled (1301015064297074201/1000000000000000000:ℚ) (14663202650225,14671213441254), powerIntervalFromScaled (1340955856524787231/1000000000000000000:ℚ) (15322518511939,15331851701206)⟩⟩,
    ⟨⟨powerIntervalFromScaled (238733748901/137053184000:ℚ) (33716622832479,33904263499236), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324)⟩,⟨powerIntervalFromScaled (1497833283405174201/1000000000000000000:ℚ) (17997807510845,18012906133482), powerIntervalFromScaled (1541175923590887231/1000000000000000000:ℚ) (18760291689904,18777141684455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739741702511/411159552000:ℚ) (36191174979613,36404358312259), powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246)⟩,⟨powerIntervalFromScaled (1745288498118574201/1000000000000000000:ℚ) (22480547035865,22506547662851), powerIntervalFromScaled (1791796780283087231/1000000000000000000:ℚ) (23357158224080,23385449183969)⟩⟩]))

private theorem secondRRRLRLLChecked : secondRRRLRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondRRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470)⟩ ![
    ⟨⟨powerIntervalFromScaled (349095010211/205579776000:ℚ) (31887430388265,32056725328663), powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511)⟩,⟨powerIntervalFromScaled (130718464325911357/100000000000000000:ℚ) (14764453049628,14772664211604), powerIntervalFromScaled (336829848082047793/250000000000000000:ℚ) (15428397359620,15437946738089)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324), powerIntervalFromScaled (719167674073/411159552000:ℚ) (34023211486540,34213972538308)⟩,⟨powerIntervalFromScaled (150541447030621357/100000000000000000:ℚ) (18130461239527,18145861292555), powerIntervalFromScaled (387243520051972793/250000000000000000:ℚ) (18898522643116,18915694944154)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185306229049/102789888000:ℚ) (36350281614210,36565134566246), powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052)⟩,⟨powerIntervalFromScaled (175346976585361357/100000000000000000:ℚ) (22633990924615,22660388978302), powerIntervalFromScaled (450051640245572793/250000000000000000:ℚ) (23516785036410,23545498174055)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (213/256:ℚ) (6672786105605,6685067665470), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (1399162558403/822319104000:ℚ) (32026750108690,32197425659511), powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675)⟩,⟨powerIntervalFromScaled (262668783129979523/200000000000000000:ℚ) (14865751211424,14874163832333), powerIntervalFromScaled (270734560024905951/200000000000000000:ℚ) (15534334703838,15544101430760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (719167674073/411159552000:ℚ) (34023211486540,34213972538308), powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794)⟩,⟨powerIntervalFromScaled (302598010686979523/200000000000000000:ℚ) (18263320580040,18279023922020), powerIntervalFromScaled (311353382227285951/200000000000000000:ℚ) (19036975554453,19054472129112)⟩⟩,
    ⟨⟨powerIntervalFromScaled (247569376627/137053184000:ℚ) (36509767569261,36726297346052), powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242)⟩,⟨powerIntervalFromScaled (352329132341399523/200000000000000000:ℚ) (22787659510339,22814457064207), powerIntervalFromScaled (361722252856245951/200000000000000000:ℚ) (23676654485861,23705791996731)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349)⟩ ![
    ⟨⟨powerIntervalFromScaled (700972537981/411159552000:ℚ) (32166399927502,32338462164675), powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760)⟩,⟨powerIntervalFromScaled (1319492855397394619/1000000000000000000:ℚ) (14967095063885,14975710222202), powerIntervalFromScaled (170002006510311717/125000000000000000:ℚ) (15640328414339,15650313639198)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794), powerIntervalFromScaled (722134101443/411159552000:ℚ) (34331308738189,34525218367125)⟩,⟨powerIntervalFromScaled (1520560009027394619/1000000000000000000:ℚ) (18396383611501,18412392092904), powerIntervalFromScaled (195569298877374217/125000000000000000:ℚ) (19175648459851,19193471267051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372095671783/205579776000:ℚ) (36669632988865,36887846806242), powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136)⟩,⟨powerIntervalFromScaled (1769816161533694619/1000000000000000000:ℚ) (22941550872834,22968749991818), powerIntervalFromScaled (227126358052511717/125000000000000000:ℚ) (23836764607484,23866328678375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (215/256:ℚ) (6811404754070,6823303721349), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (82631034913/48371712000:ℚ) (32306379969331,32479834977760), powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156)⟩,⟨powerIntervalFromScaled (1325631436555595951/1000000000000000000:ℚ) (15068482545092,15077301309793), powerIntervalFromScaled (136634912050388017/100000000000000000:ℚ) (15746376370611,15756581233136)⟩⟩,
    ⟨⟨powerIntervalFromScaled (722134101443/411159552000:ℚ) (34331308738189,34525218367125), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385)⟩,⟨powerIntervalFromScaled (1528124313441395951/1000000000000000000:ℚ) (18529648421942,18545963885155), powerIntervalFromScaled (157233649462678017/100000000000000000:ℚ) (19314539404090,19332690394538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745674557251/411159552000:ℚ) (36829878016890,37049783101136), powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808)⟩,⟨powerIntervalFromScaled (1777981241311495951/1000000000000000000:ℚ) (23095663099946,23123265840441), powerIntervalFromScaled (182540533576908017/100000000000000000:ℚ) (23997113444313,24027106253352)⟩⟩]))

private theorem secondRRRLRLRChecked : secondRRRLRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondRRRLRL : SmallRowFastTree := .split secondRRRLRLL secondRRRLRLR

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLRLLChecked secondRRRLRLRChecked

private def secondRRRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302)⟩ ![
    ⟨⟨powerIntervalFromScaled (35187752777/20557977600:ℚ) (32446690358604,32621544232156), powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046)⟩,⟨powerIntervalFromScaled (665879816651155881/500000000000000000:ℚ) (15169911602813,15178935033388), powerIntervalFromScaled (343167994455675219/250000000000000000:ℚ) (15852476461792,15862902091966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385), powerIntervalFromScaled (241700176271/137053184000:ℚ) (34640915767767,34838002251396)⟩,⟨powerIntervalFromScaled (767841471576905881/500000000000000000:ℚ) (18663113108197,18679737387527), powerIntervalFromScaled (395028299214425219/250000000000000000:ℚ) (19453646440679,19472127556872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31131573789/17131648000:ℚ) (36990502796970,37212106384808), powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088)⟩,⟨powerIntervalFromScaled (893070438569455881/500000000000000000:ℚ) (23249994287474,23278002697336), powerIntervalFromScaled (458448663206725219/250000000000000000:ℚ) (24157699047283,24188122763926)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (217/256:ℚ) (6951579451235,6963078528302), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (1410292628639/822319104000:ℚ) (32587331219550,32763590061046), powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400)⟩,⟨powerIntervalFromScaled (1337877419939219909/1000000000000000000:ℚ) (15271380194430,15280609340899), powerIntervalFromScaled (275796919320736057/200000000000000000:ℚ) (15958626586571,15969274104645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241700176271/137053184000:ℚ) (34640915767767,34838002251396), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724)⟩,⟨powerIntervalFromScaled (1543235874760919909/1000000000000000000:ℚ) (18796775775826,18813710697504), powerIntervalFromScaled (317576894547216057/200000000000000000:ℚ) (19592967631778,19611780808007)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748640984621/411159552000:ℚ) (37151507472507,37374816811088), powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559)⟩,⟨powerIntervalFromScaled (1794295045234919909/1000000000000000000:ℚ) (23404542539101,23432958657655), powerIntervalFromScaled (368435758043916057/200000000000000000:ℚ) (24318519475146,24349376260188)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824)⟩ ![
    ⟨⟨powerIntervalFromScaled (706537573099/411159552000:ℚ) (32728302676199,32905972597400), powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978)⟩,⟨powerIntervalFromScaled (83999048180601459/62500000000000000:ℚ) (15372886286834,15382322189755), powerIntervalFromScaled (277057389908172781/200000000000000000:ℚ) (16064824653099,16075695169602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724), powerIntervalFromScaled (728066956183/411159552000:ℚ) (34952033751693,35152325452676)⟩,⟨powerIntervalFromScaled (96923942811001459/62500000000000000:ℚ) (18930634538997,18947881921182), powerIntervalFromScaled (319130059482132781/200000000000000000:ℚ) (19732501048092,19751648210446)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375062099153/205579776000:ℚ) (37312892186676,37537914533559), powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563)⟩,⟨powerIntervalFromScaled (112652732621082709/62500000000000000:ℚ) (23559305966315,23588131824356), powerIntervalFromScaled (370111544539872781/200000000000000000:ℚ) (24479572794406,24510864799978)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (219/256:ℚ) (7093313081397,7104394795824), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (1415857663757/822319104000:ℚ) (32869604852383,33048691973978), powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331)⟩,⟨powerIntervalFromScaled (42190051896822643/31250000000000000:ℚ) (15474427856342,15484071546829), powerIntervalFromScaled (1391579009457041707/1000000000000000000:ℚ) (16171068578902,16182163194656)⟩⟩,
    ⟨⟨powerIntervalFromScaled (728066956183/411159552000:ℚ) (34952033751693,35152325452676), powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302)⟩,⟨powerIntervalFromScaled (48697642207166393/31250000000000000:ℚ) (19064687520415,19082249173200), powerIntervalFromScaled (1603410646154141707/1000000000000000000:ℚ) (19872244768792,19891727835156)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250535803997/137053184000:ℚ) (37474657082418,37701399705563), powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199)⟩,⟨powerIntervalFromScaled (28290420057841009/15625000000000000:ℚ) (23714282688327,23743520308130), powerIntervalFromScaled (1858931425143841707/1000000000000000000:ℚ) (24640857079239,24672586448815)⟩⟩]))

private theorem secondRRRLRRLChecked : secondRRRLRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) false)=true :=
  by decide +kernel

private def secondRRRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257)⟩ ![
    ⟨⟨powerIntervalFromScaled (354660045329/205579776000:ℚ) (33011237871738,33191748323331), powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803)⟩,⟨powerIntervalFromScaled (1356168064030021367/1000000000000000000:ℚ) (15576002888607,15585855388341), powerIntervalFromScaled (1397860749302143821/1000000000000000000:ℚ) (16277356290795,16288676096922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302), powerIntervalFromScaled (731033383553/411159552000:ℚ) (35264663862496,35468189228398)⟩,⟨powerIntervalFromScaled (1565860248666521367/1000000000000000000:ℚ) (19198932851218,19216810576633), powerIntervalFromScaled (1611165494361643821/1000000000000000000:ℚ) (20012196881416,20032017761479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188272656419/102789888000:ℚ) (37636802302448,37865272480199), powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325)⟩,⟨powerIntervalFromScaled (1818724507101021367/1000000000000000000:ℚ) (23869470832007,23899122227325), powerIntervalFromScaled (1867299872554343821/1000000000000000000:ℚ) (24802370411421,24834539279817)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (221/256:ℚ) (7236608507661,7247255213257), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (11371381591/6578552832:ℚ) (33153201857700,33335141777803), powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531)⟩,⟨powerIntervalFromScaled (1362243955667891811/1000000000000000000:ℚ) (15677609378520,15687671699763), powerIntervalFromScaled (1404132142152676691/1000000000000000000:ℚ) (16383685724798,16395231802737)⟩⟩,
    ⟨⟨powerIntervalFromScaled (731033383553/411159552000:ℚ) (35264663862496,35468189228398), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503)⟩,⟨powerIntervalFromScaled (1573390156147491811/1000000000000000000:ℚ) (19333368670892,19351564262910), powerIntervalFromScaled (1618914817549876691/1000000000000000000:ℚ) (20152355481787,20172516077043)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44386696433/24185856000:ℚ) (37799327989253,38029533010325), powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558)⟩,⟨powerIntervalFromScaled (1826856568823191811/1000000000000000000:ℚ) (24024868531801,24054935707874), powerIntervalFromScaled (1875663040055376691/1000000000000000000:ℚ) (24964110880256,24996721373637)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122)⟩ ![
    ⟨⟨powerIntervalFromScaled (712102608217/411159552000:ℚ) (33295496933512,33478872469531), powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442)⟩,⟨powerIntervalFromScaled (684154655256696091/500000000000000000:ℚ) (15779245330142,15789518475749), powerIntervalFromScaled (88149572575580029/62500000000000000:ℚ) (16490054826033,16501828247550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503), powerIntervalFromScaled (244666603641/137053184000:ℚ) (35578807268838,35785594831904)⟩,⟨powerIntervalFromScaled (790457125122746091/500000000000000000:ℚ) (19467993127179,19486508371720), powerIntervalFromScaled (101666161959717529/62500000000000000:ℚ) (20292718673919,20313220877672)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126009508841/68526592000:ℚ) (37962234285093,38194181448558), powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275)⟩,⟨powerIntervalFromScaled (917491522835746091/500000000000000000:ℚ) (24180473929666,24210958883223), powerIntervalFromScaled (117751306430786279/62500000000000000:ℚ) (25126076582495,25159130818375)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (223/256:ℚ) (7381468572290,7391662450122), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (1426987733993/822319104000:ℚ) (33438123222222,33622940530442), powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260)⟩,⟨powerIntervalFromScaled (1374364103584590937/1000000000000000000:ℚ) (15880908756605,15891393720041), powerIntervalFromScaled (141664377979742899/100000000000000000:ℚ) (16596461548671,16608463375870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (244666603641/137053184000:ℚ) (35578807268838,35785594831904), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633)⟩,⟨powerIntervalFromScaled (1588432508246190937/1000000000000000000:ℚ) (19602804375997,19621641050932), powerIntervalFromScaled (163439679153472899/100000000000000000:ℚ) (20433284569942,20454130267306)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757540266731/411159552000:ℚ) (38125521331999,38359217947275), powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614)⟩,⟨powerIntervalFromScaled (1843103914562290937/1000000000000000000:ℚ) (24336285174984,24367189894251), powerIntervalFromScaled (189237343643282899/100000000000000000:ℚ) (25288265622283,25321765709532)⟩⟩]))

private theorem secondRRRLRRRChecked : secondRRRLRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true) true)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split secondRRRLRRL secondRRRLRRR

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLRRLChecked secondRRRLRRRChecked

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443)⟩ ![
    ⟨⟨powerIntervalFromScaled (44680320361/25697472000:ℚ) (33581080846680,33767346092260), powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33724369929545,33912089286504)⟩,⟨powerIntervalFromScaled (1380408310015079333/1000000000000000000:ℚ) (15982597680031,15993295445381), powerIntervalFromScaled (1422883971364861673/1000000000000000000:ℚ) (16702903855824,16715135141161)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633), powerIntervalFromScaled (736966238293/411159552000:ℚ) (35894465135550,36104543512473)⟩,⟨powerIntervalFromScaled (1595944907546579333/1000000000000000000:ℚ) (19737800581350,19756960456508), powerIntervalFromScaled (1642129393961761673/1000000000000000000:ℚ) (20574051290010,20595242357916)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23719483763/12848736000:ℚ) (38289189271781,38524642658614), powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476)⟩,⟨powerIntervalFromScaled (1851219152525179333/1000000000000000000:ℚ) (24492300424516,24523626889219), powerIntervalFromScaled (1900720616162061673/1000000000000000000:ℚ) (25450676111074,25484624149916)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (225/256:ℚ) (7527896097044,7537619156443), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (1432552769111/822319104000:ℚ) (33724369929545,33912089286504), powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485)⟩,⟨powerIntervalFromScaled (173305238131678871/125000000000000000:ℚ) (16084310131457,16095221673443), powerIntervalFromScaled (357278427370236291/250000000000000000:ℚ) (16809379719475,16821841505770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (736966238293/411159552000:ℚ) (35894465135550,36104543512473), powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952)⟩,⟨powerIntervalFromScaled (200431428206741371/125000000000000000:ℚ) (19872979915247,19892464752418), powerIntervalFromScaled (412464093656911291/250000000000000000:ℚ) (20715016962217,20736555269416)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253502231367/137053184000:ℚ) (38453238246020,38690455734476), powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522)⟩,⟨powerIntervalFromScaled (232416092087616371/125000000000000000:ℚ) (24648517842309,24680268023677), powerIntervalFromScaled (477265604421161291/250000000000000000:ℚ) (25613306167565,25647704249587)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061)⟩ ![
    ⟨⟨powerIntervalFromScaled (143533528667/82231910400:ℚ) (33867990593284,34057170244485), powerIntervalFromScaled (1438117804229/822319104000:ℚ) (34011942960167,34202589097314)⟩,⟨powerIntervalFromScaled (1392464864061974091/1000000000000000000:ℚ) (16186044150755,16197170434746), powerIntervalFromScaled (717666483918116451/500000000000000000:ℚ) (16915887120405,16928580440856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952), powerIntervalFromScaled (739932665663/411159552000:ℚ) (36211638623653,36425036515352)⟩,⟨powerIntervalFromScaled (1610952040184774091/1000000000000000000:ℚ) (20008340557618,20028152110560), powerIntervalFromScaled (828788854820016451/500000000000000000:ℚ) (20856179722534,20878067129596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (380994953893/205579776000:ℚ) (38617668396075,38856657326522), powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180)⟩,⟨powerIntervalFromScaled (1867432644341074091/1000000000000000000:ℚ) (24804935599640,24837111460414), powerIntervalFromScaled (958699408361416451/500000000000000000:ℚ) (25776153917644,25811004125796)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (227/256:ℚ) (7675893883506,7685127963061), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (1438117804229/822319104000:ℚ) (34011942960167,34202589097314), powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896)⟩,⟨powerIntervalFromScaled (1398477162515502219/1000000000000000000:ℚ) (16287797786540,16299139768569), powerIntervalFromScaled (720770860120255943/500000000000000000:ℚ) (17022424048105,17035349926297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739932665663/411159552000:ℚ) (36211638623653,36425036515352), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701)⟩,⟨powerIntervalFromScaled (1618446728864102219/1000000000000000000:ℚ) (20143880696237,20164020710678), powerIntervalFromScaled (832646687610505943/500000000000000000:ℚ) (20997537714703,21019776074028)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763473121471/411159552000:ℚ) (38782479863083,39023247586180), powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640)⟩,⟨powerIntervalFromScaled (1875530852807102219/1000000000000000000:ℚ) (24961551874956,24994155369390), powerIntervalFromScaled (962864894557455943/500000000000000000:ℚ) (25939217494309,25974521902906)⟩⟩]))

private theorem secondRRRRLLLChecked : secondRRRRLLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941)⟩ ![
    ⟨⟨powerIntervalFromScaled (360225080447/205579776000:ℚ) (34156227152276,34348345975896), powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34300843291501,34494441010934)⟩,⟨powerIntervalFromScaled (1404478776000595371/1000000000000000000:ℚ) (16389569096106,16401127722883), powerIntervalFromScaled (1447739940621849447/1000000000000000000:ℚ) (17128988500698,17142147950619)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701), powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783)⟩,⟨powerIntervalFromScaled (1625935469524195371/1000000000000000000:ℚ) (20279598526637,20300068740283), powerIntervalFromScaled (1673003347706749447/1000000000000000000:ℚ) (21139089090177,21161680245992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63746361263/34263296000:ℚ) (38947672787956,39190226664640), powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858)⟩,⟨powerIntervalFromScaled (1883623339568595371/1000000000000000000:ℚ) (25118364853783,25151397927652), powerIntervalFromScaled (1934055310814249447/1000000000000000000:ℚ) (26102495037597,26138255712328)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (229/256:ℚ) (7825464713411,7834191481941), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (1443682839347/822319104000:ℚ) (34300843291501,34494441010934), powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932)⟩,⟨powerIntervalFromScaled (1410469680214881761/1000000000000000000:ℚ) (16491356145348,16503132354274), powerIntervalFromScaled (1453927603026554941/1000000000000000000:ℚ) (17235578484881,17248972510933)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14566648883/8061952000:ℚ) (36530328890391,36747075081783), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132)⟩,⟨powerIntervalFromScaled (1633418240103881761/1000000000000000000:ℚ) (20415492252039,20436294394578), powerIntervalFromScaled (1680707603546554941/1000000000000000000:ℚ) (21280832008041,21303777796408)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766439548841/411159552000:ℚ) (39113247311387,39357594712858), powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556)⟩,⟨powerIntervalFromScaled (1891710082203481761/1000000000000000000:ℚ) (25275372728695,25308837319298), powerIntervalFromScaled (1942375357888954941/1000000000000000000:ℚ) (26265984694542,26302203692468)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475)⟩ ![
    ⟨⟨powerIntervalFromScaled (723232678453/411159552000:ℚ) (34445791499540,34640874332932), powerIntervalFromScaled (289849574893/164463820800:ℚ) (34591071897903,34787646072190)⟩,⟨powerIntervalFromScaled (56657994038604829/40000000000000000:ℚ) (16593157008675,16605151727855), powerIntervalFromScaled (730052340808494107/500000000000000000:ℚ) (17342192015834,17355821612846)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132), powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036)⟩,⟨powerIntervalFromScaled (65635800745884829/40000000000000000:ℚ) (20551560083264,20572695876371), powerIntervalFromScaled (844203059650794107/500000000000000000:ℚ) (21422764634931,21446066883749)⟩⟩,
    ⟨⟨powerIntervalFromScaled (383961381263/205579776000:ℚ) (39279203573847,39525351881556), powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223)⟩,⟨powerIntervalFromScaled (75991642335832829/40000000000000000:ℚ) (25432573699215,25466471735381), powerIntervalFromScaled (975344953260144107/500000000000000000:ℚ) (26429684619096,26466363988657)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (231/256:ℚ) (7976611348951,7984812306475), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (289849574893/164463820800:ℚ) (34591071897903,34787646072190), powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807)⟩,⟨powerIntervalFromScaled (142241926416771549/100000000000000000:ℚ) (16694969768956,16707183917214), powerIntervalFromScaled (1466271150670844681/1000000000000000000:ℚ) (17448827117148,17462693270390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (745865520403/411159552000:ℚ) (36850537089254,37070660449036), powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537)⟩,⟨powerIntervalFromScaled (164836578330281549/100000000000000000:ℚ) (20687800238672,20709271396014), powerIntervalFromScaled (1696098871643844681/1000000000000000000:ℚ) (21564885144961,21588545673971)⟩⟩,
    ⟨⟨powerIntervalFromScaled (256468658737/137053184000:ℚ) (39445541715586,39693498321223), powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115)⟩,⟨powerIntervalFromScaled (190786624593601549/100000000000000000:ℚ) (25589965971780,25624299373875), powerIntervalFromScaled (1958998933001644681/1000000000000000000:ℚ) (26593592972065,26630734753084)⟩⟩]))

private theorem secondRRRRLLRChecked : secondRRRRLLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRRLL : SmallRowFastTree := .split secondRRRRLLL secondRRRRLLR

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLLChecked secondRRRRLLRChecked

private def secondRRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676694059/6046464000:ℚ) (34736684607910,34934756358807), powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34882629750692,35082205322685)⟩,⟨powerIntervalFromScaled (1428377895846596101/1000000000000000000:ℚ) (16796792517431,16809227004325), powerIntervalFromScaled (1472426984580765943/1000000000000000000:ℚ) (17555481820765,17569585505960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537), powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433)⟩,⟨powerIntervalFromScaled (1655830512323596101/1000000000000000000:ℚ) (20824210944082,20846019171324), powerIntervalFromScaled (1703785837355565943/1000000000000000000:ℚ) (21707191719655,21731212340442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96361148737/51394944000:ℚ) (39612261876636,39862034182115), powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258)⟩,⟨powerIntervalFromScaled (1915935622719196101/1000000000000000000:ℚ) (25747547759668,25782318439596), powerIntervalFromScaled (1967302413738065943/1000000000000000000:ℚ) (26757707921061,26795314144745)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (233/256:ℚ) (8129336533088,8136993011771), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (1454812909583/822319104000:ℚ) (34882629750692,35082205322685), powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526)⟩,⟨powerIntervalFromScaled (1434325722132417269/1000000000000000000:ℚ) (16898623353642,16911279079477), powerIntervalFromScaled (46205379932899979/31250000000000000:ℚ) (17662154166902,17676496350238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748831947773/411159552000:ℚ) (37172264370010,37395793850433), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277)⟩,⟨powerIntervalFromScaled (1663289184064217269/1000000000000000000:ℚ) (20960790432687,20982937427498), powerIntervalFromScaled (26741671770748427/15625000000000000:ℚ) (21849682547870,21874065063869)⟩⟩,
    ⟨⟨powerIntervalFromScaled (772372403581/411159552000:ℚ) (39779364196812,40030959614258), powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445)⟩,⟨powerIntervalFromScaled (1923999166744417269/1000000000000000000:ℚ) (25905317282931,25940527144142), powerIntervalFromScaled (30868755081948427/15625000000000000:ℚ) (26922027640429,26960100329375)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943)⟩ ![
    ⟨⟨powerIntervalFromScaled (728797713571/411159552000:ℚ) (35028907447193,35229993093526), powerIntervalFromScaled (1460377944701/822319104000:ℚ) (35175517818170,35378119800832)⟩,⟨powerIntervalFromScaled (1440262719262532833/1000000000000000000:ℚ) (17000460385374,17013338241218), powerIntervalFromScaled (1484706645105495739/1000000000000000000:ℚ) (17768842203977,17783423842122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277), powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379)⟩,⟨powerIntervalFromScaled (1670741776981932833/1000000000000000000:ℚ) (21097536945004,21120024397060), powerIntervalFromScaled (1719142316560195739/1000000000000000000:ℚ) (21992355825727,22017102032227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (128975936211/68526592000:ℚ) (39946848815707,40200274767445), powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240)⟩,⟨powerIntervalFromScaled (1932056856113932833/1000000000000000000:ℚ) (26063272768344,26098923705842), powerIntervalFromScaled (1983892644146295739/1000000000000000000:ℚ) (27086550311196,27125091479395)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (235/256:ℚ) (8283642989847,8290736154943), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1460377944701/822319104000:ℚ) (35175517818170,35378119800832), powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910)⟩,⟨powerIntervalFromScaled (1446188863579078687/1000000000000000000:ℚ) (17102301728574,17115402596269), powerIntervalFromScaled (1490830421068943657/1000000000000000000:ℚ) (17875543988544,17890366028660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (250599458381/137053184000:ℚ) (37495511878725,37722476515379), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807)⟩,⟨powerIntervalFromScaled (1678188269634578687/1000000000000000000:ℚ) (21234448728785,21257278319779), powerIntervalFromScaled (1726811784158643657/1000000000000000000:ℚ) (22135209756537,22160321440683)⟩⟩,
    ⟨⟨powerIntervalFromScaled (775338830951/411159552000:ℚ) (40114715872702,40369979791240), powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980)⟩,⟨powerIntervalFromScaled (1940108669032278687/1000000000000000000:ℚ) (26221412449345,26257506349687), powerIntervalFromScaled (1992179347175943657/1000000000000000000:ℚ) (27251274121005,27290285773845)⟩⟩]))

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (73158023113/41115955200:ℚ) (35322460984192,35526585573910), powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35469737065643,35675390541869)⟩,⟨powerIntervalFromScaled (181513016441052713/125000000000000000:ℚ) (17204145507283,17217470259464), powerIntervalFromScaled (748471730292065417/500000000000000000:ℚ) (17982257585231,17997320964984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388)⟩,⟨powerIntervalFromScaled (210703580085015213/125000000000000000:ℚ) (21371524038957,21394697442599), powerIntervalFromScaled (867237686668015417/500000000000000000:ℚ) (22278242550740,22303721491541)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194205511159/102789888000:ℚ) (40282965506958,40540074834980), powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769)⟩,⟨powerIntervalFromScaled (243519322975627713/125000000000000000:ℚ) (26379734565967,26416273307273), powerIntervalFromScaled (1000230205587065417/500000000000000000:ℚ) (27416197264061,27455681398331)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (1465942979819/822319104000:ℚ) (35469737065643,35675390541869), powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621)⟩,⟨powerIntervalFromScaled (1458008499660670353/1000000000000000000:ℚ) (17305989853582,17319539353686), powerIntervalFromScaled (300609147720338213/200000000000000000:ℚ) (18088981066669,18104286714244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707)⟩,⟨powerIntervalFromScaled (1693062868876070353/1000000000000000000:ℚ) (21508761137555,21532280019581), powerIntervalFromScaled (348426612282058213/200000000000000000:ℚ) (22421452425834,22447300394163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (259435086107/137053184000:ℚ) (40451597857422,40710560047769), powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488)⟩,⟨powerIntervalFromScaled (1956194578838570353/1000000000000000000:ℚ) (26538237364796,26575222816753), powerIntervalFromScaled (401747162617678213/200000000000000000:ℚ) (27581317941081,27621276544976)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (734362748689/411159552000:ℚ) (35617346182722,35824534833621), powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35765288455443,35974018577884)⟩,⟨powerIntervalFromScaled (731950972314104351/500000000000000000:ℚ) (17407832907508,17421608009794), powerIntervalFromScaled (754568615090538249/500000000000000000:ℚ) (18195712513428,18211261347542)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707), powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112)⟩,⟨powerIntervalFromScaled (850245466538904351/500000000000000000:ℚ) (21646158293642,21670024311820), powerIntervalFromScaled (874892412901938249/500000000000000000:ℚ) (22564837606309,22591056364910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22934955059/12092928000:ℚ) (40620613062826,40881435578488), powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789)⟩,⟨powerIntervalFromScaled (982114316319304351/500000000000000000:ℚ) (26696919098896,26734353122766), powerIntervalFromScaled (1008502764985788249/500000000000000000:ℚ) (27746634359224,27787069412350)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1471508014937/822319104000:ℚ) (35765288455443,35974018577884), powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178)⟩,⟨powerIntervalFromScaled (1469784443185358111/1000000000000000000:ℚ) (17509672817007,17523674366567), powerIntervalFromScaled (757608955244853279/500000000000000000:ℚ) (18302450013952,18318242943870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709)⟩,⟨powerIntervalFromScaled (1707912812238758111/1000000000000000000:ℚ) (21783713783261,21807928587394), powerIntervalFromScaled (878715322021403279/500000000000000000:ℚ) (22708396323581,22734987627073)⟩⟩,
    ⟨⟨powerIntervalFromScaled (781271685691/411159552000:ℚ) (40790011261689,41052701575789), powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098)⟩,⟨powerIntervalFromScaled (1972256723809958111/1000000000000000000:ℚ) (26855778027773,26893662476393), powerIntervalFromScaled (1012634769490853279/500000000000000000:ℚ) (27912144732053,27953058205427)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (92143158281/51394944000:ℚ) (35913564003636,36123841903178), powerIntervalFromScaled (295414610011/164463820800:ℚ) (36062172946946,36274004937832)⟩,⟨powerIntervalFromScaled (295131194437402247/200000000000000000:ℚ) (17611507737853,17625736570630), powerIntervalFromScaled (380321938700494103/250000000000000000:ℚ) (18409191664499,18425229590044)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368)⟩,⟨powerIntervalFromScaled (343065697081722247/200000000000000000:ℚ) (21921425889352,21945991121286), powerIntervalFromScaled (441267623438894103/250000000000000000:ℚ) (22852126815927,22879092410807)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16307393737/8565824000:ℚ) (40959792592316,41224358188098), powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616)⟩,⟨powerIntervalFromScaled (396055766211002247/200000000000000000:ℚ) (27014812417302,27053149135096), powerIntervalFromScaled (508381954345094103/250000000000000000:ℚ) (28077847279460,28119241135519)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (295414610011/164463820800:ℚ) (36062172946946,36274004937832), powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981)⟩,⟨powerIntervalFromScaled (1481516508588193717/1000000000000000000:ℚ) (17713335833601,17727792776398), powerIntervalFromScaled (1527346738498505893/1000000000000000000:ℚ) (18515935569078,18532219380648)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721)⟩,⟨powerIntervalFromScaled (1722737931733293717/1000000000000000000:ℚ) (22059292901702,22084210195332), powerIntervalFromScaled (1772704352672505893/1000000000000000000:ℚ) (22996027328420,23023368953070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (784238113061/411159552000:ℚ) (41129957192799,41396405563616), powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320)⟩,⟨powerIntervalFromScaled (1988294933173493717/1000000000000000000:ℚ) (27174020539683,27212811362663), powerIntervalFromScaled (2041780342532405893/1000000000000000000:ℚ) (28243740227629,28285616420234)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (739927783807/411159552000:ℚ) (36211115404839,36424507809981), powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36360391496595,36575350647565)⟩,⟨powerIntervalFromScaled (1487366029443423729/1000000000000000000:ℚ) (17815155275517,17829841146020), powerIntervalFromScaled (1533394837065250117/1000000000000000000:ℚ) (18622679839392,18639210417968)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165)⟩,⟨powerIntervalFromScaled (1730141130453723729/1000000000000000000:ℚ) (22197313116876,22222584098149), powerIntervalFromScaled (1780332198625250117/1000000000000000000:ℚ) (23140096112881,23167815497571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (392860663373/205579776000:ℚ) (41300505201018,41568843850320), powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962)⟩,⟨powerIntervalFromScaled (1996305009061323729/1000000000000000000:ℚ) (27333400673386,27372647429159), powerIntervalFromScaled (2050027091904950117/1000000000000000000:ℚ) (28409821808981,28452182283417)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (1482638085173/822319104000:ℚ) (36360391496595,36575350647565), powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333)⟩,⟨powerIntervalFromScaled (74660225595255491/50000000000000000:ℚ) (17916964242517,17931879849301), powerIntervalFromScaled (1539432026092320717/1000000000000000000:ℚ) (18729422594764,18746200811931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860)⟩,⟨powerIntervalFromScaled (86876903045255491/50000000000000000:ℚ) (22335484838152,22361111125076), powerIntervalFromScaled (1787954009545020717/1000000000000000000:ℚ) (23284331427793,23312430294685)⟩⟩,
    ⟨⟨powerIntervalFromScaled (262401513477/137053184000:ℚ) (41471436754644,41741673195962), powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073)⟩,⟨powerIntervalFromScaled (100215451885500491/50000000000000000:ℚ) (27492951103096,27532655610871), powerIntervalFromScaled (2058268043066320717/1000000000000000000:ℚ) (28576090262115,28618936955098)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (371355150683/205579776000:ℚ) (36510001341315,36726533578333), powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461)⟩,⟨powerIntervalFromScaled (37246347477133139/25000000000000000:ℚ) (17858515516602,17873299129890), powerIntervalFromScaled (1560644631235334767/1000000000000000000:ℚ) (19105987423984,19123646171377)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471)⟩,⟨powerIntervalFromScaled (43393766709443139/25000000000000000:ℚ) (22302072510871,22327612766318), powerIntervalFromScaled (1812350491336334767/1000000000000000000:ℚ) (23747888625022,23777215724834)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197171938529/102789888000:ℚ) (41642751991135,41914893748073), powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708)⟩,⟨powerIntervalFromScaled (50078224101683139/25000000000000000:ℚ) (27469409558222,27509046441521), powerIntervalFromScaled (2083903514360034767/1000000000000000000:ℚ) (29095242008404,29139615730030)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (29819712757/16446382080:ℚ) (36810222765143,37029920229461), powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533)⟩,⟨powerIntervalFromScaled (375346605656933271/250000000000000000:ℚ) (18059941555719,18075181192698), powerIntervalFromScaled (786366175551963441/500000000000000000:ℚ) (19321612812952,19339780555363)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159)⟩,⟨powerIntervalFromScaled (437605989526808271/250000000000000000:ℚ) (22576827123124,22603076945466), powerIntervalFromScaled (913820806933263441/500000000000000000:ℚ) (24039886834447,24069994269720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (131942363581/68526592000:ℚ) (41986534061504,42262509060708), powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034)⟩,⟨powerIntervalFromScaled (504754388065958271/250000000000000000:ℚ) (27786902514847,27827453836386), powerIntervalFromScaled (1050217284677013441/500000000000000000:ℚ) (29431562549656,29476932612933)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (187068834121/102789888000:ℚ) (37111780625514,37334668781533), powerIntervalFromScaled (751057854043/411159552000:ℚ) (37414675868758,37640780249683)⟩,⟨powerIntervalFromScaled (756437147090765417/500000000000000000:ℚ) (18261288133496,18276986825405), powerIntervalFromScaled (1584776097186175177/1000000000000000000:ℚ) (19537204292657,19555884391135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813)⟩,⟨powerIntervalFromScaled (882535855550065417/500000000000000000:ℚ) (22852149740721,22879115395404), powerIntervalFromScaled (1842908307199175177/1000000000000000000:ℚ) (24332528475244,24363423056887)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99327576107/51394944000:ℚ) (42331852507620,42611690964034), powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339)⟩,⟨powerIntervalFromScaled (1017440741196065417/500000000000000000:ℚ) (28105037822571,28146510639701), powerIntervalFromScaled (2116942135251775177/1000000000000000000:ℚ) (29768607966092,29814982036631)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (751057854043/411159552000:ℚ) (37414675868758,37640780249683), powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031)⟩,⟨powerIntervalFromScaled (762158668035275261/500000000000000000:ℚ) (18462541084489,18478701790809), powerIntervalFromScaled (1596775678525726619/1000000000000000000:ℚ) (19752747127532,19771942868230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631)⟩,⟨powerIntervalFromScaled (889846883481625261/500000000000000000:ℚ) (23128027136773,23155714826269), powerIntervalFromScaled (1858150398885726619/1000000000000000000:ℚ) (24625799890369,24657488364409)⟩⟩,
    ⟨⟨powerIntervalFromScaled (398793518113/205579776000:ℚ) (42678708421656,42962440630339), powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417)⟩,⟨powerIntervalFromScaled (1025360295680175261/500000000000000000:ℚ) (28423802084099,28466203387518), powerIntervalFromScaled (2133426036764326619/1000000000000000000:ℚ) (30106364418638,30153750093472)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (376920185801/205579776000:ℚ) (37718909438357,37948255646031), powerIntervalFromScaled (756622889161/411159552000:ℚ) (38024482274964,38257095979699)⟩,⟨powerIntervalFromScaled (47991105377892787/31250000000000000:ℚ) (18663686358966,18680311967659), powerIntervalFromScaled (321746181149031943/200000000000000000:ℚ) (19968226697246,19987941291641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147)⟩,⟨powerIntervalFromScaled (56071561459792787/31250000000000000:ℚ) (23404446184909,23432862048818), powerIntervalFromScaled (374673543597991943/200000000000000000:ℚ) (24919687522624,24952176570283)⟩⟩,
    ⟨⟨powerIntervalFromScaled (66712788633/34263296000:ℚ) (43027102892490,43314759228417), powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587)⟩,⟨powerIntervalFromScaled (16144802480514603/7812500000000000:ℚ) (28743181995643,28786518709487), powerIntervalFromScaled (429977220026791943/200000000000000000:ℚ) (30444818161243,30493222968903)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (756622889161/411159552000:ℚ) (38024482274964,38257095979699), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (773534113748087231/500000000000000000:ℚ) (18864710021204,18881803348962), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (904430076377837231/500000000000000000:ℚ) (23681393857558,23710543972707), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩,
    ⟨⟨powerIntervalFromScaled (401759945483/205579776000:ℚ) (43377037005723,43668647923587), powerIntervalFromScaled (3150337181/1606092000:ℚ) (43728511843702,44024107877721)⟩,⟨powerIntervalFromScaled (1041161850286037231/500000000000000000:ℚ) (29063164345428,29107443327371), powerIntervalFromScaled (2166322153110483797/1000000000000000000:ℚ) (30783955539431,30833386940020)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T6Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T6Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T6Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T6Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T6Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T6Pack4Fast.wy smallRowParametersB9T6Pack4Fast.wz smallRowParametersB9T6Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB9T7Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(319/100:ℚ), (16/5:ℚ)⟩ : RatInterval),⟨![(5748944929/6424368000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)],![(2038921517/2141456000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)]⟩,(5148299273129/8000000000000:ℚ),(4665619273129/8000000000000:ℚ),(21413/125000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (4645486063/25697472000:ℚ) (232118455374,236122984726)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66341846251809049/125000000000000000:ℚ) (3974210318845,3979439230831)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (4645486063/25697472000:ℚ) (232118455374,236122984726), powerIntervalFromScaled (15407736677/51394944000:ℚ) (706318515346,714878780821)⟩,⟨powerIntervalFromScaled (113904482769765771/250000000000000000:ℚ) (3182077593034,3187273680966), powerIntervalFromScaled (351747666478397427/500000000000000000:ℚ) (5991250603790,5995625565061)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2414697937/12848736000:ℚ) (252816428291,257078210059), powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102)⟩,⟨powerIntervalFromScaled (112473019637740771/250000000000000000:ℚ) (3123995006991,3129178387845), powerIntervalFromScaled (350712767832547427/500000000000000000:ℚ) (5965591666414,5969984400843)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (15407736677/51394944000:ℚ) (706318515346,714878780821), powerIntervalFromScaled (7386447581/20557977600:ℚ) (1051965530364,1062788771187)⟩,⟨powerIntervalFromScaled (309269615845479513/500000000000000000:ℚ) (4967080001176,4972035062816), powerIntervalFromScaled (184758648331360317/250000000000000000:ℚ) (6437160563366,6441202232760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1595946611/5139494400:ℚ) (763159852993,772137306102), powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260)⟩,⟨powerIntervalFromScaled (305128732641829513/500000000000000000:ℚ) (4870503698742,4875498821314), powerIntervalFromScaled (183337614890185317/250000000000000000:ℚ) (6365169917210,6369268455287)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (7386447581/20557977600:ℚ) (1051965530364,1062788771187), powerIntervalFromScaled (5381125307/12848736000:ℚ) (1473763983395,1486646839136)⟩,⟨powerIntervalFromScaled (659166693339394803/1000000000000000000:ℚ) (5449349798522,5454065772451), powerIntervalFromScaled (777065655782896209/1000000000000000000:ℚ) (6925297047775,6928923506859)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (746084821626996209/1000000000000000000:ℚ) (6526804842031,6530774096347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19109803291/51394944000:ℚ) (1134328392590,1145606435260), powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877)⟩,⟨powerIntervalFromScaled (647812789765294803/1000000000000000000:ℚ) (5313166277709,5317956168762), powerIntervalFromScaled (768829369560296209/1000000000000000000:ℚ) (6818636347319,6822357838930)⟩⟩])))

private theorem firstLLChecked : firstLL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (5381125307/12848736000:ℚ) (1473763983395,1486646839136), powerIntervalFromScaled (92214769463/205579776000:ℚ) (1713973930180,1727770326581)⟩,⟨powerIntervalFromScaled (176944522718491113/250000000000000000:ℚ) (6044452720316,6048790332300), powerIntervalFromScaled (15347439700403247/20000000000000000:ℚ) (6799817187522,6803555201155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (927505853/2141456000:ℚ) (1586852306838,1600185874877), powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856)⟩,⟨powerIntervalFromScaled (173672505311616113/250000000000000000:ℚ) (5882332043182,5886781363203), powerIntervalFromScaled (15121263053517247/20000000000000000:ℚ) (6654342313692,6658205527256)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (92214769463/205579776000:ℚ) (1713973930180,1727770326581), powerIntervalFromScaled (49165767007/102789888000:ℚ) (1974091765435,1988704299543)⟩,⟨powerIntervalFromScaled (714258397398718721/1000000000000000000:ℚ) (6125233377297,6129513006226), powerIntervalFromScaled (193334699521062687/250000000000000000:ℚ) (6876969601520,6880639411324)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (674859975756518721/1000000000000000000:ℚ) (5639349972789,5643954746486), powerIntervalFromScaled (183998414933537687/250000000000000000:ℚ) (6398614982986,6402687244676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381364945/822319104:ℚ) (1844424400196,1858651022856), powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666)⟩,⟨powerIntervalFromScaled (699301885286418721/1000000000000000000:ℚ) (5939301031815,5943711813956), powerIntervalFromScaled (190073437770662687/250000000000000000:ℚ) (6708648504702,6712465505163)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (49165767007/102789888000:ℚ) (1974091765435,1988704299543), powerIntervalFromScaled (20889659713/41115955200:ℚ) (2254374996022,2269692115959)⟩,⟨powerIntervalFromScaled (143249654159658619/200000000000000000:ℚ) (6150105640744,6154367110392), powerIntervalFromScaled (774850714289796449/1000000000000000000:ℚ) (6896562348724,6900214641511)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (134999531885098619/200000000000000000:ℚ) (5641025936466,5645629688263), powerIntervalFromScaled (735546498171596449/1000000000000000000:ℚ) (6392953076582,6397029804132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25410477653/51394944000:ℚ) (2123260837508,2138269420666), powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106)⟩,⟨powerIntervalFromScaled (139857496876718619/200000000000000000:ℚ) (5939122873997,5943533777873), powerIntervalFromScaled (759933807082496449/1000000000000000000:ℚ) (6704022690607,6707843651968)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (20889659713/41115955200:ℚ) (2254374996022,2269692115959), powerIntervalFromScaled (27641265779/51394944000:ℚ) (2555068602473,2570965151318)⟩,⟨powerIntervalFromScaled (713756957286440109/1000000000000000000:ℚ) (6118970652891,6123254831604), powerIntervalFromScaled (96489782759065071/125000000000000000:ℚ) (6858576969243,6862263150782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (670746437534940109/1000000000000000000:ℚ) (5589349742215,5593984675840), powerIntervalFromScaled (91342851417752571/125000000000000000:ℚ) (6332228592364,6336352766482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1058260637/2015488000:ℚ) (2423635674869,2439299980106), powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148)⟩,⟨powerIntervalFromScaled (694654581603440109/1000000000000000000:ℚ) (5881894934610,5886344547295), powerIntervalFromScaled (94374024273477571/125000000000000000:ℚ) (6640616889957,6644491683799)⟩⟩]))

private theorem firstLRLLChecked : firstLRLL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def firstLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (27641265779/51394944000:ℚ) (2555068602473,2570965151318), powerIntervalFromScaled (116681827667/205579776000:ℚ) (2876406332548,2892744042577)⟩,⟨powerIntervalFromScaled (706796711286878621/1000000000000000000:ℚ) (6032248615788,6036594854521), powerIntervalFromScaled (764555532737962577/1000000000000000000:ℚ) (6763494669578,6767264362217)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (662121659105278621/1000000000000000000:ℚ) (5484969671126,5489665506817), powerIntervalFromScaled (721600211352362577/1000000000000000000:ℚ) (6217158315405,6221370117890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14280407417/25697472000:ℚ) (2745809682470,2761988908148), powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592)⟩,⟨powerIntervalFromScaled (685414013385378621/1000000000000000000:ℚ) (5768271109007,5772795219046), powerIntervalFromScaled (745481424738262577/1000000000000000000:ℚ) (6519117400122,6523092933454)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (116681827667/205579776000:ℚ) (2876406332548,2892744042577), powerIntervalFromScaled (61399296109/102789888000:ℚ) (3218611798123,3235239742325)⟩,⟨powerIntervalFromScaled (69538296923541873/100000000000000000:ℚ) (5890880831400,5895324418328), powerIntervalFromScaled (75278041146183903/100000000000000000:ℚ) (6612298779807,6616197338201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60271966849/102789888000:ℚ) (3090031712180,3106571021592), powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801)⟩,⟨powerIntervalFromScaled (67157985728781873/100000000000000000:ℚ) (5599468714926,5604097596056), powerIntervalFromScaled (73141787349863903/100000000000000000:ℚ) (6340751228305,6344868793169)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (61399296109/102789888000:ℚ) (3218611798123,3235239742325), powerIntervalFromScaled (198576649/302323200:ℚ) (3966475207536,3983182241751)⟩,⟨powerIntervalFromScaled (160270456157769511/250000000000000000:ℚ) (5232944111596,5237775226602), powerIntervalFromScaled (752414494722615623/1000000000000000000:ℚ) (6607617497841,6611519968155)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (148003328024944511/250000000000000000:ℚ) (4659863987831,4664936947655), powerIntervalFromScaled (706186354693415623/1000000000000000000:ℚ) (6024662328687,6029013912245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2114076801/3426329600:ℚ) (3456539857833,3473270861801), powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496)⟩,⟨powerIntervalFromScaled (153003109614144511/250000000000000000:ℚ) (4890919326160,4895906205651), powerIntervalFromScaled (728621688751615623/1000000000000000000:ℚ) (6305472892867,6309617709653)⟩⟩])

private theorem firstLRLRChecked : firstLRLR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split firstLRLL firstLRLR

private theorem firstLRLChecked : firstLRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split firstLRLLChecked firstLRLRChecked

private def firstLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (198576649/302323200:ℚ) (3966475207536,3983182241751), powerIntervalFromScaled (5748944929/6424368000:ℚ) (7831898024587,7840602680480)⟩,⟨powerIntervalFromScaled (144734885144873787/500000000000000000:ℚ) (1643463019961,1647697207999), powerIntervalFromScaled (365521239623312769/500000000000000000:ℚ) (6336011445571,6340132688123)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8715372299/12848736000:ℚ) (4257318907123,4273876103496), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (350979054643962769/500000000000000000:ℚ) (5972190595179,5976578773717)⟩⟩]

private theorem firstLRRChecked : firstLRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (5748944929/6424368000:ℚ) (7831898024587,7840602680480), powerIntervalFromScaled (29112544267/25697472000:ℚ) (13142427055888,13158835956014)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (199330079601776213/500000000000000000:ℚ) (2619568150733,2624573082051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (29112544267/25697472000:ℚ) (13142427055888,13158835956014), powerIntervalFromScaled (12868370617/10278988800:ℚ) (16356306374174,16393095484588)⟩,⟨powerIntervalFromScaled (54933821133378621/1000000000000000000:ℚ) (146023985211,146906063772), powerIntervalFromScaled (458205222993715623/1000000000000000000:ℚ) (3208432657069,3213634010826)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5005348887/4282912000:ℚ) (14068652261357,14090598727567), powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359)⟩,⟨powerIntervalFromScaled (147556341680278621/1000000000000000000:ℚ) (615866514273,618317389722), powerIntervalFromScaled (573742208770815623/1000000000000000000:ℚ) (4451863340871,4456999851860)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (12868370617/10278988800:ℚ) (16356306374174,16393095484588), powerIntervalFromScaled (17614654409/12848736000:ℚ) (19955382157298,20018437958444)⟩,⟨powerIntervalFromScaled (65201440237366113/250000000000000000:ℚ) (1411872063010,1415815973238), powerIntervalFromScaled (92977444689890071/125000000000000000:ℚ) (6497959445562,6501952193778)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33182430503/25697472000:ℚ) (17503663853621,17548465342359), powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385)⟩,⟨powerIntervalFromScaled (93885377223541113/250000000000000000:ℚ) (2401252507207,2406138654244), powerIntervalFromScaled (110545254264152571/125000000000000000:ℚ) (8361039361664,8363172215133)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (17614654409/12848736000:ℚ) (19955382157298,20018437958444), powerIntervalFromScaled (147033999823/102789888000:ℚ) (21901484850949,21980027599230)⟩,⟨powerIntervalFromScaled (547989592982794803/1000000000000000000:ℚ) (4163803835252,4169005345838), powerIntervalFromScaled (824884968742296209/1000000000000000000:ℚ) (7554693607608,7557712816292)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9083191921/6424368000:ℚ) (21349794350385,21423862724385), powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164)⟩,⟨powerIntervalFromScaled (687430812291494803/1000000000000000000:ℚ) (5793010747705,5797518906497), powerIntervalFromScaled (978936969435696209/1000000000000000000:ℚ) (9694672562582,9695100924880)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (147033999823/102789888000:ℚ) (21901484850949,21980027599230), powerIntervalFromScaled (76575382187/51394944000:ℚ) (23946366169885,24042039529859)⟩,⟨powerIntervalFromScaled (329793296952279513/500000000000000000:ℚ) (5454406945895,5459120080834), powerIntervalFromScaled (239622599461485317/250000000000000000:ℚ) (9401136401069,9401963685461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (350900500924229513/500000000000000000:ℚ) (5970243695430,5974633219185), powerIntervalFromScaled (249191131034710317/250000000000000000:ℚ) (9952906213023,9952973159277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75815872549/51394944000:ℚ) (23429284789597,23520547606164), powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677)⟩,⟨powerIntervalFromScaled (406183293884679513/500000000000000000:ℚ) (7388273170599,7391460469775), powerIntervalFromScaled (281682672556935317/250000000000000000:ℚ) (11895281546477,11898227838874)⟩⟩])

private theorem firstRRLLChecked : firstRRLL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def firstRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (76575382187/51394944000:ℚ) (23946366169885,24042039529859), powerIntervalFromScaled (6370701157/4111595520:ℚ) (26090794218755,26205295900910)⟩,⟨powerIntervalFromScaled (770563561816882697/1000000000000000000:ℚ) (6841051147959,6844752864333), powerIntervalFromScaled (545928384292597427/500000000000000000:ℚ) (11363541512917,11365614397413)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (808510732561182697/1000000000000000000:ℚ) (7337247715487,7340485488812), powerIntervalFromScaled (562628976018247427/500000000000000000:ℚ) (11872672701058,11875581154824)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2632206991/1713164800:ℚ) (25614197966585,25724442453677), powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538)⟩,⟨powerIntervalFromScaled (937346741486882697/1000000000000000000:ℚ) (9100585806834,9101808027126), powerIntervalFromScaled (637484788223997427/500000000000000000:ℚ) (14238173674753,14245354335265)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (6370701157/4111595520:ℚ) (26090794218755,26205295900910), powerIntervalFromScaled (324651822401/205579776000:ℚ) (27200571560992,27325140548803)⟩,⟨powerIntervalFromScaled (4671267446024019/5000000000000000:ℚ) (9056873527114,9058152021472), powerIntervalFromScaled (1110297434359469573/1000000000000000000:ℚ) (11643768976026,11646297817522)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (4836783070567519/5000000000000000:ℚ) (9528074553831,9528730903508), powerIntervalFromScaled (1141040104163369573/1000000000000000000:ℚ) (12115651608830,12118969916471)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82116546911/51394944000:ℚ) (27905352709295,28036423979538), powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300)⟩,⟨powerIntervalFromScaled (5578546691294019/5000000000000000:ℚ) (11726413110130,11729078272715), powerIntervalFromScaled (1301104742509169573/1000000000000000000:ℚ) (14664672820215,14672686513523)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (324651822401/205579776000:ℚ) (27200571560992,27325140548803), powerIntervalFromScaled (41346073369/25697472000:ℚ) (28335512630303,28470592987483)⟩,⟨powerIntervalFromScaled (247945741315090771/250000000000000000:ℚ) (9880533825933,9880703034719), powerIntervalFromScaled (1174037256772565429/1000000000000000000:ℚ) (12628607350364,12632813614322)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (255561401989865771/250000000000000000:ℚ) (10325201843103,10325673362503), powerIntervalFromScaled (1201972192725465429/1000000000000000000:ℚ) (13068028296508,13073018960439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (55794477001/34263296000:ℚ) (29091019375889,29233213630300), powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126)⟩,⟨powerIntervalFromScaled (295206936687515771/250000000000000000:ℚ) (12734990270254,12739384459022), powerIntervalFromScaled (1372712091436865429/1000000000000000000:ℚ) (15853150294866,15863577330369)⟩⟩]))

private theorem firstRRLRChecked : firstRRLR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split firstRRLL firstRRLR

private theorem firstRRLChecked : firstRRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split firstRRLLChecked firstRRLRChecked

private def firstRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (41346073369/25697472000:ℚ) (28335512630303,28470592987483), powerIntervalFromScaled (336885351503/205579776000:ℚ) (29495706832094,29641748997567)⟩,⟨powerIntervalFromScaled (131138942985612153/125000000000000000:ℚ) (10722253217947,10723320236655), powerIntervalFromScaled (154703249887509049/125000000000000000:ℚ) (13635639976689,13641675040865)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (134598368906937153/125000000000000000:ℚ) (11136128440893,11137838551794), powerIntervalFromScaled (157825388691184049/125000000000000000:ℚ) (14037741572362,14044537027557)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21316721023/12848736000:ℚ) (30303541786520,30457341334126), powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016)⟩,⟨powerIntervalFromScaled (155739307438324653/125000000000000000:ℚ) (13768669178319,13774953954024), powerIntervalFromScaled (180542752868121549/125000000000000000:ℚ) (17070543214487,17083574444189)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (336885351503/205579776000:ℚ) (29495706832094,29641748997567), powerIntervalFromScaled (679887467557/411159552000:ℚ) (30085301432132,30236995387389)⟩,⟨powerIntervalFromScaled (142002822928281523/125000000000000000:ℚ) (12038236140380,12041423101754), powerIntervalFromScaled (1240879072994904101/1000000000000000000:ℚ) (13687803457804,13693936218863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34736821073/20557977600:ℚ) (31543015258122,31708909236016), powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389)⟩,⟨powerIntervalFromScaled (167594178253631523/125000000000000000:ℚ) (15319154139949,15328480476769), powerIntervalFromScaled (1451681011294904101/1000000000000000000:ℚ) (17196854329732,17210163024910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (679887467557/411159552000:ℚ) (30085301432132,30236995387389), powerIntervalFromScaled (10088297531/6046464000:ℚ) (30681242242307,30838702952861)⟩,⟨powerIntervalFromScaled (1165186463261341411/1000000000000000000:ℚ) (12490366204915,12494330182239), powerIntervalFromScaled (1271877720783331581/1000000000000000000:ℚ) (14187978561053,14195062372013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1188404079698041411/1000000000000000000:ℚ) (12854013166048,12858619113305), powerIntervalFromScaled (1293746059712531581/1000000000000000000:ℚ) (14544189112171,14551965658195)⟩⟩,
    ⟨⟨powerIntervalFromScaled (350518547911/205579776000:ℚ) (32172888039888,32345014770389), powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227)⟩,⟨powerIntervalFromScaled (1373945124036941411/1000000000000000000:ℚ) (15873867282681,15884337544997), powerIntervalFromScaled (1486809223719931581/1000000000000000000:ℚ) (17805455408334,17820119434012)⟩⟩]))

private theorem firstRRRLLChecked : firstRRRLL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (10088297531/6046464000:ℚ) (30681242242307,30838702952861), powerIntervalFromScaled (692120996659/411159552000:ℚ) (31283540071500,31446883278385)⟩,⟨powerIntervalFromScaled (1194295224387974201/1000000000000000000:ℚ) (12946800814660,12951572937785), powerIntervalFromScaled (651414542485420529/500000000000000000:ℚ) (14692950364929,14701019922237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1215952662568274201/1000000000000000000:ℚ) (13289699270749,13295093695250), powerIntervalFromScaled (661543085480470529/500000000000000000:ℚ) (15026417873035,15035152044676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29472407091/17131648000:ℚ) (32809533691720,32988017982227), powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105)⟩,⟨powerIntervalFromScaled (1407124369329274201/1000000000000000000:ℚ) (16434494145313,16446148693715), powerIntervalFromScaled (760966939871420529/500000000000000000:ℚ) (18420565555682,18436629639093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (692120996659/411159552000:ℚ) (31283540071500,31446883278385), powerIntervalFromScaled (69823776121/41115955200:ℚ) (31892205650802,32061547866020)⟩,⟨powerIntervalFromScaled (1223347446772495951/1000000000000000000:ℚ) (13407419330433,13413030329585), powerIntervalFromScaled (333432903244772793/250000000000000000:ℚ) (15202595438968,15211685026622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1243407419800195951/1000000000000000000:ℚ) (13728388802010,13734597771916), powerIntervalFromScaled (338084849149997793/250000000000000000:ℚ) (15512082624573,15521803611636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (356819222273/205579776000:ℚ) (33452963737581,33637931226105), powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868)⟩,⟨powerIntervalFromScaled (1440289813380595951/1000000000000000000:ℚ) (17000925567626,17013804440145), powerIntervalFromScaled (389263375815972793/250000000000000000:ℚ) (19042073369604,19059581911523)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (69823776121/41115955200:ℚ) (31892205650802,32061547866020), powerIntervalFromScaled (704354525761/411159552000:ℚ) (32507249634761,32682708136786)⟩,⟨powerIntervalFromScaled (19567839695941009/15625000000000000:ℚ) (13872103990802,13878584196589), powerIntervalFromScaled (341145946349175219/250000000000000000:ℚ) (15716793124433,15726936613607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (19855732268403509/15625000000000000:ℚ) (14169957770361,14177006872785), powerIntervalFromScaled (345376028739100219/250000000000000000:ℚ) (16001055427047,16011791917848)⟩⟩,
    ⟨⟨powerIntervalFromScaled (179984779727/102789888000:ℚ) (34103189618586,34294766768868), powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021)⟩,⟨powerIntervalFromScaled (23022502145603509/15625000000000000:ℚ) (17573054950191,17587197861781), powerIntervalFromScaled (398041662705050219/250000000000000000:ℚ) (19669869928506,19688867002323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (704354525761/411159552000:ℚ) (32507249634761,32682708136786), powerIntervalFromScaled (88808911289/51394944000:ℚ) (33128682602582,33310375431940)⟩,⟨powerIntervalFromScaled (1281276744838490937/1000000000000000000:ℚ) (14340739753663,14348119097183), powerIntervalFromScaled (1395384114715843821/1000000000000000000:ℚ) (16235425387047,16246656235827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1298029542422390937/1000000000000000000:ℚ) (14614284794469,14622199136510), powerIntervalFromScaled (1410578737210743821/1000000000000000000:ℚ) (16493210876965,16504991058955)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24207993109/13705318400:ℚ) (34760222694315,34958536791021), powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081)⟩,⟨powerIntervalFromScaled (1506574050793890937/1000000000000000000:ℚ) (18150778117587,18166224459694), powerIntervalFromScaled (1627271910329943821/1000000000000000000:ℚ) (20303848662859,20324378013742)⟩⟩]))

private theorem firstRRRLRChecked : firstRRRLR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRL : SmallRowFastTree := .split firstRRRLL firstRRRLR

private theorem firstRRRLChecked : firstRRRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRLLChecked firstRRRLRChecked

private def firstRRRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (88808911289/51394944000:ℚ) (33128682602582,33310375431940), powerIntervalFromScaled (716588054863/411159552000:ℚ) (33756515059314,33944561014216)⟩,⟨powerIntervalFromScaled (1310151126757002219/1000000000000000000:ℚ) (14813214150755,14821522163816), powerIntervalFromScaled (1426131144136061673/1000000000000000000:ℚ) (16758376681423,16770727934654)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1325194024095702219/1000000000000000000:ℚ) (15061250974993,15070055184869), powerIntervalFromScaled (1439561706182961673/1000000000000000000:ℚ) (16988425988392,17001277548889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (45783779227/25697472000:ℚ) (35424074244104,35629253388081), powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904)⟩,⟨powerIntervalFromScaled (1539690290909202219/1000000000000000000:ℚ) (18733993192225,18750782032442), powerIntervalFromScaled (1662367899904861673/1000000000000000000:ℚ) (20943905236388,20966010280543)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (716588054863/411159552000:ℚ) (33756515059314,33944561014216), powerIntervalFromScaled (1439292874277/822319104000:ℚ) (34072834358855,34264101661457)⟩,⟨powerIntervalFromScaled (1356036856996181761/1000000000000000000:ℚ) (15573811005591,15583658989419), powerIntervalFromScaled (1424706005674149447/1000000000000000000:ℚ) (16734023361244,16746321914562)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1369332187250081761/1000000000000000000:ℚ) (15796405686985,15806714521007), powerIntervalFromScaled (1437240123860249447/1000000000000000000:ℚ) (16948590055875,16961354661252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (369420570997/205579776000:ℚ) (36094755468301,36306928571904), powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999)⟩,⟨powerIntervalFromScaled (1589860897894881761/1000000000000000000:ℚ) (19628449934766,19647347906802), powerIntervalFromScaled (1663133776028349447/1000000000000000000:ℚ) (20957941832890,20980081749093)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1439292874277/822319104000:ℚ) (34072834358855,34264101661457), powerIntervalFromScaled (361352409707/205579776000:ℚ) (34390757436999,34585276069038)⟩,⟨powerIntervalFromScaled (137059551026291549/100000000000000000:ℚ) (15817607949344,15827960914547), powerIntervalFromScaled (719933840650894107/500000000000000000:ℚ) (16993678381762,17006541417323)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (138300290288131549/100000000000000000:ℚ) (16026311799779,16037101329277), powerIntervalFromScaled (725747865026044107/500000000000000000:ℚ) (17193661880712,17206963546707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (29679659167/16446382080:ℚ) (36432660687114,36648379364999), powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975)⟩,⟨powerIntervalFromScaled (160657814308881549/100000000000000000:ℚ) (19929371653032,19948992441438), powerIntervalFromScaled (840248750797744107/500000000000000000:ℚ) (21276962627152,21299898716581)⟩⟩]))

private theorem firstRRRRLLChecked : firstRRRRLL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def firstRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (361352409707/205579776000:ℚ) (34390757436999,34585276069038), powerIntervalFromScaled (1451526403379/822319104000:ℚ) (34710285586526,34908085623252)⟩,⟨powerIntervalFromScaled (1385138490763117269/1000000000000000000:ℚ) (16062320511708,16073185758344), powerIntervalFromScaled (1455015014637465943/1000000000000000000:ℚ) (17254331804314,17267767199106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1396648494308317269/1000000000000000000:ℚ) (16256827866327,16268104101620), powerIntervalFromScaled (1465727356083965943/1000000000000000000:ℚ) (17439415212525,17453260449087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (62095151363/34263296000:ℚ) (36772277489488,36991574271975), powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354)⟩,⟨powerIntervalFromScaled (1623290496012017269/1000000000000000000:ℚ) (20231631363890,20251984725338), powerIntervalFromScaled (1697857929447665943/1000000000000000000:ℚ) (21597424259330,21621167006986)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (1451526403379/822319104000:ℚ) (34710285586526,34908085623252), powerIntervalFromScaled (145764316793/82231910400:ℚ) (35031420095796,35232531705706)⟩,⟨powerIntervalFromScaled (1399665640414678687/1000000000000000000:ℚ) (16307935458338,16319320236269), powerIntervalFromScaled (1470147835592895739/1000000000000000000:ℚ) (17515970081480,17529985661253)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1410268791983478687/1000000000000000000:ℚ) (16487939811136,16499708702632), powerIntervalFromScaled (1479934819629295739/1000000000000000000:ℚ) (17685835571591,17700230827010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (748292153537/411159552000:ℚ) (37113607253792,37336514771354), powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665)⟩,⟨powerIntervalFromScaled (1639997807141278687/1000000000000000000:ℚ) (20535217069277,20556312719579), powerIntervalFromScaled (1715214898688795739/1000000000000000000:ℚ) (21919314492745,21943874342572)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (145764316793/82231910400:ℚ) (35031420095796,35232531705706), powerIntervalFromScaled (1463759932481/822319104000:ℚ) (35354162248777,35558615693358)⟩,⟨powerIntervalFromScaled (1414176802675970353/1000000000000000000:ℚ) (16554439686723,16566351195644), powerIntervalFromScaled (742632987866515417/500000000000000000:ℚ) (17778579795595,17793183334879)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1423863627951070353/1000000000000000000:ℚ) (16719633688512,16731901126791), powerIntervalFromScaled (747058970034665417/500000000000000000:ℚ) (17932908606405,17947860267380)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22101249727/12092928000:ℚ) (37456651353682,37683202336665), powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483)⟩,⟨powerIntervalFromScaled (1656699928464570353/1000000000000000000:ℚ) (20840116889468,20861964503563), powerIntervalFromScaled (866284125022765417/500000000000000000:ℚ) (22242621207348,22268008562202)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (1463759932481/822319104000:ℚ) (35354162248777,35558615693358), powerIntervalFromScaled (183734587129/102789888000:ℚ) (35678513325081,35886338958550)⟩,⟨powerIntervalFromScaled (1428671822518758111/1000000000000000000:ℚ) (16801820223054,16814265612530), powerIntervalFromScaled (750184634123838249/500000000000000000:ℚ) (18042147655744,18057346877858)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1437432835820458111/1000000000000000000:ℚ) (16951895679797,16964667495704), powerIntervalFromScaled (754138269232088249/500000000000000000:ℚ) (18180620091004,18196134482708)⟩⟩,
    ⟨⟨powerIntervalFromScaled (251530942633/137053184000:ℚ) (37801411158137,38031638436483), powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465)⟩,⟨powerIntervalFromScaled (1673396713454758111/1000000000000000000:ℚ) (21146319060324,21168928272275), powerIntervalFromScaled (874958912919588249/500000000000000000:ℚ) (22567332397043,22593557618667)⟩⟩]))

private theorem firstRRRRLRChecked : firstRRRRLR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  by decide +kernel

private def firstRRRRL : SmallRowFastTree := .split firstRRRRLL firstRRRRLR

private theorem firstRRRRLChecked : firstRRRRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split firstRRRRLLChecked firstRRRRLRChecked

private def firstRRRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (183734587129/102789888000:ℚ) (35678513325081,35886338958550), powerIntervalFromScaled (86823144799/48371712000:ℚ) (36004474599994,36215702869044)⟩,⟨powerIntervalFromScaled (1443150546401693717/1000000000000000000:ℚ) (17050064219222,17063050588723), powerIntervalFromScaled (378864386980794103/250000000000000000:ℚ) (18306660494845,18322463071912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1450976250738693717/1000000000000000000:ℚ) (17184712090696,17197994055428), powerIntervalFromScaled (380602609380994103/250000000000000000:ℚ) (18428955922367,18445039308521)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18943579127/10278988800:ℚ) (38147888031498,38381824534465), powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388)⟩,⟨powerIntervalFromScaled (1690088017043393717/1000000000000000000:ℚ) (21453811930612,21477192333605), powerIntervalFromScaled (441815867489394103/250000000000000000:ℚ) (22893436167089,22920509576091)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (86823144799/48371712000:ℚ) (36004474599994,36215702869044), powerIntervalFromScaled (741055113067/411159552000:ℚ) (36332047344513,36546708788058)⟩,⟨powerIntervalFromScaled (72880641112250491/50000000000000000:ℚ) (17299158949918,17312693348858), powerIntervalFromScaled (1530530651114550117/1000000000000000000:ℚ) (18572105266833,18588518819801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (73224685468250491/50000000000000000:ℚ) (17418069348707,17431867173912), powerIntervalFromScaled (1536519461580250117/1000000000000000000:ℚ) (18677902117903,18694560700847)⟩⟩,
    ⟨⟨powerIntervalFromScaled (760893502261/411159552000:ℚ) (38496083333495,38733762089388), powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186)⟩,⟨powerIntervalFromScaled (85338684779755491/50000000000000000:ℚ) (21762583959436,21786745105775), powerIntervalFromScaled (1784605027827350117/1000000000000000000:ℚ) (23220920731588,23248852607413)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (741055113067/411159552000:ℚ) (36332047344513,36546708788058), powerIntervalFromScaled (297645398137/164463820800:ℚ) (36661232825376,36879358074296)⟩,⟨powerIntervalFromScaled (36801462485128139/25000000000000000:ℚ) (17549091809842,17563181237615), powerIntervalFromScaled (1545588415718834767/1000000000000000000:ℚ) (18838469043954,18855501142614)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (36949626246123139/25000000000000000:ℚ) (17651954000629,17666273338495), powerIntervalFromScaled (1550603436559334767/1000000000000000000:ℚ) (18927444813037,18944684733805)⟩⟩,
    ⟨⟨powerIntervalFromScaled (127340639907/68526592000:ℚ) (38845998419292,39087452555186), powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983)⟩,⟨powerIntervalFromScaled (43086340172075639/25000000000000000:ℚ) (22072623713748,22097575114854), powerIntervalFromScaled (1801942346387534767/1000000000000000000:ℚ) (23549774411065,23578574991979)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (297645398137/164463820800:ℚ) (36661232825376,36879358074296), powerIntervalFromScaled (373585938809/205579776000:ℚ) (36992032305089,37213652081983)⟩,⟨powerIntervalFromScaled (371621857162758271/250000000000000000:ℚ) (17799850311012,17814501717038), powerIntervalFromScaled (780315340574463441/500000000000000000:ℚ) (19105739014154,19123397177162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (372862527946458271/250000000000000000:ℚ) (17886352710162,17901199153517), powerIntervalFromScaled (782331094977663441/500000000000000000:ℚ) (19177570258870,19195397597265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (767194176623/411159552000:ℚ) (39197634639513,39442897380983), powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134)⟩,⟨powerIntervalFromScaled (435031902516183271/250000000000000000:ℚ) (22383919865949,22409670992366), powerIntervalFromScaled (909637637032013441/500000000000000000:ℚ) (23879985630140,23909665113209)⟩⟩]))

private theorem firstRRRRRLChecked : firstRRRRRL.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  by decide +kernel

private def firstRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (373585938809/205579776000:ℚ) (36992032305089,37213652081983), powerIntervalFromScaled (1500460519787/822319104000:ℚ) (37324447041968,37549592160900)⟩,⟨powerIntervalFromScaled (750449731069515417/500000000000000000:ℚ) (18051422080147,18066642363912), powerIntervalFromScaled (1575657288307875177/1000000000000000000:ℚ) (19373902478549,19392194173450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (752444368115915417/500000000000000000:ℚ) (18121252255573,18136631337980), powerIntervalFromScaled (1578695550804175177/1000000000000000000:ℚ) (19428264819913,19446685594587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (192586128451/102789888000:ℚ) (39550993340278,39800098011134), powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252)⟩,⟨powerIntervalFromScaled (878397782828965417/500000000000000000:ℚ) (22696461191555,22723021472947), powerIntervalFromScaled (1836603660743075177/1000000000000000000:ℚ) (24211542915240,24242111456313)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1500460519787/822319104000:ℚ) (37324447041968,37549592160900), powerIntervalFromScaled (753288642169/411159552000:ℚ) (37658478290159,37887179656415)⟩,⟨powerIntervalFromScaled (757647226695775261/500000000000000000:ℚ) (18303794856189,18319590867290), powerIntervalFromScaled (1590668079564126619/1000000000000000000:ℚ) (19642946848992,19661879492245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (759150382820675261/500000000000000000:ℚ) (18356639527465,18372556723325), powerIntervalFromScaled (1592703349657926619/1000000000000000000:ℚ) (19679514971893,19698535140428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51566323399/27410636800:ℚ) (39906075863239,40159055885252), powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254)⟩,⟨powerIntervalFromScaled (886728667759325261/500000000000000000:ℚ) (23010236566974,23037615392133), powerIntervalFromScaled (1853927357748026619/1000000000000000000:ℚ) (24544434892443,24575902606136)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (753288642169/411159552000:ℚ) (37658478290159,37887179656415), powerIntervalFromScaled (1512694048889/822319104000:ℚ) (37994127299675,38226415909513)⟩,⟨powerIntervalFromScaled (47802258039774037/31250000000000000:ℚ) (18556956487851,18573335026041), powerIntervalFromScaled (321132579745311943/200000000000000000:ℚ) (19912859645711,19932440602714)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (11966297217683353/7812500000000000:ℚ) (18592501526600,18608962251248), powerIntervalFromScaled (321337083712031943/200000000000000000:ℚ) (19931307299643,19950932758630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (388322594083/205579776000:ℚ) (40262883545610,40519772438254), powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383)⟩,⟨powerIntervalFromScaled (13985256115764603/7812500000000000:ℚ) (23325234967319,23353441684165), powerIntervalFromScaled (374249243562711943/200000000000000000:ℚ) (24878650285328,24911027245009)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1512694048889/822319104000:ℚ) (37994127299675,38226415909513), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (772016364983637231/500000000000000000:ℚ) (18810894931292,18827862746529), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (772522208057437231/500000000000000000:ℚ) (18828825361785,18845834971597), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (779795525347/411159552000:ℚ) (40621417720201,40882249100383), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (903380886009937231/500000000000000000:ℚ) (23641445464311,23670489379905), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩]))

private theorem firstRRRRRRChecked : firstRRRRRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def firstRRRRR : SmallRowFastTree := .split firstRRRRRL firstRRRRRR

private theorem firstRRRRRChecked : firstRRRRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRRLChecked firstRRRRRRChecked

private def firstRRRR : SmallRowFastTree := .split firstRRRRL firstRRRRR

private theorem firstRRRRChecked : firstRRRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRRLChecked firstRRRRRChecked

private def firstRRR : SmallRowFastTree := .split firstRRRL firstRRRR

private theorem firstRRRChecked : firstRRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split firstRRRLChecked firstRRRRChecked

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB9T7Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB9T7Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (2406741139/8565824000:ℚ) (612424443736,620248773348)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (66103887417921549/125000000000000000:ℚ) (3953463301753,3958694440844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/3212184000:ℚ) (18499920571,19036706711), powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (65872638410784049/125000000000000000:ℚ) (3933333943432,3938567095069)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (2406741139/8565824000:ℚ) (612424443736,620248773348), powerIntervalFromScaled (20189391763/51394944000:ℚ) (1280106915995,1292124066590)⟩,⟨powerIntervalFromScaled (99473350625540771/250000000000000000:ℚ) (2612232473748,2617233847540), powerIntervalFromScaled (332732367060297427/500000000000000000:ℚ) (5525355501153,5530028105731)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/1284873600:ℚ) (397577034569,403447990770), powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596)⟩,⟨powerIntervalFromScaled (107265091475390771/250000000000000000:ℚ) (2915537158588,2920662047940), powerIntervalFromScaled (343474737518647427/500000000000000000:ℚ) (5787103272023,5791615253444)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1851033307/6424368000:ℚ) (647268408963,655373041400), powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670)⟩,⟨powerIntervalFromScaled (97508597273540771/250000000000000000:ℚ) (2537417295180,2542380694668), powerIntervalFromScaled (330990168798947427/500000000000000000:ℚ) (5483264491634,5487961298899)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (20189391763/51394944000:ℚ) (1280106915995,1292124066590), powerIntervalFromScaled (3075181897/6852659200:ℚ) (1715638115969,1729440278950)⟩,⟨powerIntervalFromScaled (275937040457329513/500000000000000000:ℚ) (4206866380224,4212059932498), powerIntervalFromScaled (170413938315135317/250000000000000000:ℚ) (5722258005599,5726811380923)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/856582400:ℚ) (970112409453,980454432596), powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557)⟩,⟨powerIntervalFromScaled (293700487876979513/500000000000000000:ℚ) (4607076010568,4612166375118), powerIntervalFromScaled (178163800978685317/250000000000000000:ℚ) (6105217386704,6109511524937)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/12848736000:ℚ) (1358332307690,1370714200670), powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932)⟩,⟨powerIntervalFromScaled (270563932358229513/500000000000000000:ℚ) (4088076644278,4093290606843), powerIntervalFromScaled (168458303522760317/250000000000000000:ℚ) (5626856572234,5631468941281)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (3075181897/6852659200:ℚ) (1715638115969,1729440278950), powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062)⟩,⟨powerIntervalFromScaled (584156308146794803/1000000000000000000:ℚ) (4570054094152,4575156151765), powerIntervalFromScaled (710698397222396209/1000000000000000000:ℚ) (6080814360457,6085126061660)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/5139494400:ℚ) (1361773871923,1374171330557), powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438)⟩,⟨powerIntervalFromScaled (623735845609194803/1000000000000000000:ℚ) (5027982049703,5032910470067), powerIntervalFromScaled (746084821626996209/1000000000000000000:ℚ) (6526804842031,6530774096347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11853774283/25697472000:ℚ) (1822744320866,1836902440932), powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836)⟩,⟨powerIntervalFromScaled (570028823769394803/1000000000000000000:ℚ) (4409955180785,4415102840866), powerIntervalFromScaled (699987776732696209/1000000000000000000:ℚ) (5947788336991,5952193310936)⟩⟩])))

private theorem secondLLChecked : secondLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791)⟩ ![
    ⟨⟨powerIntervalFromScaled (6484584173/12848736000:ℚ) (2221507569873,2236750691062), powerIntervalFromScaled (36500763899/68526592000:ℚ) (2501348497720,2517153934960)⟩,⟨powerIntervalFromScaled (157209932509016113/250000000000000000:ℚ) (5088023312177,5092924439235), powerIntervalFromScaled (13851952527447247/20000000000000000:ℚ) (5856542136265,5861008644537)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/642436800:ℚ) (1826784342383,1840955316438), powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425)⟩,⟨powerIntervalFromScaled (167580199822391113/250000000000000000:ℚ) (5584184065882,5588822079217), powerIntervalFromScaled (14641398982427247/20000000000000000:ℚ) (6348987071198,6353098233717)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/1000:ℚ) (2362480253863,2378025534836), powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203)⟩,⟨powerIntervalFromScaled (153208150102941113/250000000000000000:ℚ) (4900469455711,4905452437509), powerIntervalFromScaled (13570007159467247/20000000000000000:ℚ) (5683715223692,5688292707685)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1888299236850,1902660949791), powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745)⟩ ![
    ⟨⟨powerIntervalFromScaled (36500763899/68526592000:ℚ) (2501348497720,2517153934960), powerIntervalFromScaled (57625618313/102789888000:ℚ) (2799390291144,2815637884345)⟩,⟨powerIntervalFromScaled (631565038918518721/1000000000000000000:ℚ) (5120174764201,5125060860359), powerIntervalFromScaled (173650335332562687/250000000000000000:ℚ) (5881238294206,5885688346454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/604646400:ℚ) (2087425313681,2102343242425), powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965)⟩,⟨powerIntervalFromScaled (674859975756518721/1000000000000000000:ℚ) (5639349972789,5643954746486), powerIntervalFromScaled (183998414933537687/250000000000000000:ℚ) (6398614982986,6402687244676)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28157189621/51394944000:ℚ) (2661163746794,2677225231203), powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629)⟩,⟨powerIntervalFromScaled (613550405890118721/1000000000000000000:ℚ) (4908832516651,4913812063461), powerIntervalFromScaled (169654954105712687/250000000000000000:ℚ) (5685172906820,5689749485782)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1622376795908,1635844226745), powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139)⟩ ![
    ⟨⟨powerIntervalFromScaled (57625618313/102789888000:ℚ) (2799390291144,2815637884345), powerIntervalFromScaled (24200036311/41115955200:ℚ) (3115820236074,3132379241700)⟩,⟨powerIntervalFromScaled (125995911644838619/200000000000000000:ℚ) (5101462552199,5106357431464), powerIntervalFromScaled (692320861718896449/1000000000000000000:ℚ) (5853133522144,5857602290078)⟩⟩,
    ⟨⟨powerIntervalFromScaled (889928211/1713164800:ℚ) (2367133926617,2382688515965), powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687)⟩,⟨powerIntervalFromScaled (134999531885098619/200000000000000000:ℚ) (5641025936466,5645629688263), powerIntervalFromScaled (735546498171596449/1000000000000000000:ℚ) (6392953076582,6397029804132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14820201653/25697472000:ℚ) (2979340670786,2995784214629), powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162)⟩,⟨powerIntervalFromScaled (121965650415598619/200000000000000000:ℚ) (4865514731323,4870511849744), powerIntervalFromScaled (674325823754696449/1000000000000000000:ℚ) (5632849449701,5637458180309)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1378305289279,1390776965139), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (24200036311/41115955200:ℚ) (3115820236074,3132379241700), powerIntervalFromScaled (10562427207/17131648000:ℚ) (3450818282298,3467547703108)⟩,⟨powerIntervalFromScaled (624098702107440109/1000000000000000000:ℚ) (5032243252085,5037169768932), powerIntervalFromScaled (85721717258415071/125000000000000000:ℚ) (5772681341868,5777202619392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/10278988800:ℚ) (2666129503327,2682198229687), powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833)⟩,⟨powerIntervalFromScaled (670746437534940109/1000000000000000000:ℚ) (5589349742215,5593984675840), powerIntervalFromScaled (91342851417752571/125000000000000000:ℚ) (6332228592364,6336352766482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10374538997/17131648000:ℚ) (3317212269680,3333892303162), powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923)⟩,⟨powerIntervalFromScaled (601680295925940109/1000000000000000000:ℚ) (4771111590797,4776145093542), powerIntervalFromScaled (83204316838340071/125000000000000000:ℚ) (5527409244795,5532080656741)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830)⟩ ![
    ⟨⟨powerIntervalFromScaled (10562427207/17131648000:ℚ) (3450818282298,3467547703108), powerIntervalFromScaled (132498071413/205579776000:ℚ) (3804557660211,3821306550409)⟩,⟨powerIntervalFromScaled (613940460503678621/1000000000000000000:ℚ) (4913378867815,4918356538770), powerIntervalFromScaled (674980564755462577/1000000000000000000:ℚ) (5640817841963,5645421720682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/513949440:ℚ) (2984621816329,3001070348833), powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393)⟩,⟨powerIntervalFromScaled (662121659105278621/1000000000000000000:ℚ) (5484969671126,5489665506817), powerIntervalFromScaled (721600211352362577/1000000000000000000:ℚ) (6217158315405,6221370117890)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8151707669/12848736000:ℚ) (3674971879839,3691731764923), powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101)⟩,⟨powerIntervalFromScaled (589123319734478621/1000000000000000000:ℚ) (4626766098521,4631850071275), powerIntervalFromScaled (652565205001362577/1000000000000000000:ℚ) (5370037252139,5374796872289)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (954407745167,964653907830), powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524)⟩ ![
    ⟨⟨powerIntervalFromScaled (132498071413/205579776000:ℚ) (3804557660211,3821306550409), powerIntervalFromScaled (69123508171/102789888000:ℚ) (4177205420463,4193813169088)⟩,⟨powerIntervalFromScaled (59952562655911873/100000000000000000:ℚ) (4746244468201,4751287114498), powerIntervalFromScaled (65996527869553903/100000000000000000:ℚ) (5458968964638,5463679532815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/3426329600:ℚ) (3322811976426,3339494564393), powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452)⟩,⟨powerIntervalFromScaled (64914164062271873/100000000000000000:ℚ) (5329049183835,5333830707693), powerIntervalFromScaled (70813984707403903/100000000000000000:ℚ) (6048953348057,6053287769809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34090044361/51394944000:ℚ) (4052805596899,4069477958101), powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446)⟩,⟨powerIntervalFromScaled (57217695442331873/100000000000000000:ℚ) (4434183197390,4439324480779), powerIntervalFromScaled (63514048502673903/100000000000000000:ℚ) (5162451739439,5167317633635)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (773873629130,782927499524), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (69123508171/102789888000:ℚ) (4177205420463,4193813169088), powerIntervalFromScaled (748724531/1027898880:ℚ) (4979866187804,4995672462552)⟩,⟨powerIntervalFromScaled (134958200637744511/250000000000000000:ℚ) (4073833074549,4079049157022), powerIntervalFromScaled (656555132488615623/1000000000000000000:ℚ) (5417930039525,5422663501926)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/5139494400:ℚ) (3680893198415,3697653028452), powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064)⟩,⟨powerIntervalFromScaled (148003328024944511/250000000000000000:ℚ) (4659863987831,4664936947655), powerIntervalFromScaled (706186354693415623/1000000000000000000:ℚ) (6024662328687,6029013912245)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5928876341/8565824000:ℚ) (4450892858938,4467299890446), powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510)⟩,⟨powerIntervalFromScaled (126754558513794511/250000000000000000:ℚ) (3718186316574,3723431654829), powerIntervalFromScaled (629186388641115623/1000000000000000000:ℚ) (5092109443542,5097008676334)⟩⟩])

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (748724531/1027898880:ℚ) (4979866187804,4995672462552), powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928)⟩,⟨powerIntervalFromScaled (87705332822473787/500000000000000000:ℚ) (792275244961,795142717993), powerIntervalFromScaled (314851690609912769/500000000000000000:ℚ) (5098205243984,5103101642180)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/428291200:ℚ) (4457466115607,4473867367064), powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104)⟩,⟨powerIntervalFromScaled (116746013663673787/500000000000000000:ℚ) (1201743571440,1205377250326), powerIntervalFromScaled (340971694219762769/500000000000000000:ℚ) (5725775494489,5730326651163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4817460677/6424368000:ℚ) (5308515502681,5323818147510), powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708)⟩,⟨powerIntervalFromScaled (57606723333473787/500000000000000000:ℚ) (429502605926,431433337150), powerIntervalFromScaled (298419224866062769/500000000000000000:ℚ) (4715288802233,4720342571407)⟩⟩]

private theorem secondLRRChecked : secondLRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154)⟩ ![
    ⟨⟨powerIntervalFromScaled (2038921517/2141456000:ℚ) (8976788187651,8981193726928), powerIntervalFromScaled (1777411949/1511616000:ℚ) (14258015666195,14281129381696)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (46941084089/156250000000:ℚ) (1734822506642,1739158000353)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8393696676123,8400380110104), powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (171240147024976213/500000000000000000:ℚ) (2099618652484,2104293479199)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3150337181/3212184000:ℚ) (9581302977888,9583165916708), powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1988933449213/5000000000000:ℚ) (2611212048952,2616212925551)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (473661427033,480273494154), powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691)⟩ ![
    ⟨⟨powerIntervalFromScaled (1777411949/1511616000:ℚ) (14258015666195,14281129381696), powerIntervalFromScaled (4412063413/3426329600:ℚ) (17397610786651,17441656807774)⟩,⟨powerIntervalFromScaled (166492682164078621/1000000000000000000:ℚ) (734290350186,737027774286), powerIntervalFromScaled (563061355312315623/1000000000000000000:ℚ) (4331658638973,4336825604423)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/256974720:ℚ) (13694048650859,13713720682829), powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766)⟩,⟨powerIntervalFromScaled (110095980630478621/1000000000000000000:ℚ) (401998273076,403843445631), powerIntervalFromScaled (510190059311515623/1000000000000000000:ℚ) (3752116213476,3757360782398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2594629349/2141456000:ℚ) (15225512285641,15254766898426), powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900)⟩,⟨powerIntervalFromScaled (263242344108678621/1000000000000000000:ℚ) (1431126453442,1435096449856), powerIntervalFromScaled (682510746124915623/1000000000000000000:ℚ) (5732715694326,5737262464458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1155763005128,1167154842691), powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292)⟩ ![
    ⟨⟨powerIntervalFromScaled (4412063413/3426329600:ℚ) (17397610786651,17441656807774), powerIntervalFromScaled (17982474031/12848736000:ℚ) (20879302610333,20949606939353)⟩,⟨powerIntervalFromScaled (91234050549291113/250000000000000000:ℚ) (2303117054203,2307940731529), powerIntervalFromScaled (104617056951252571/125000000000000000:ℚ) (7716000559863,7718851860986)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2569747200:ℚ) (16872593634910,16912943847766), powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821)⟩,⟨powerIntervalFromScaled (78108621755766113/250000000000000000:ℚ) (1836772199407,1841212652003), powerIntervalFromScaled (98761169932102571/125000000000000000:ℚ) (7095010173727,7098480615119)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17050989779/12848736000:ℚ) (18583491877224,18636150715900), powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995)⟩,⟨powerIntervalFromScaled (120881077813616113/250000000000000000:ℚ) (3469901038881,3475138313138), powerIntervalFromScaled (122619167809277571/125000000000000000:ℚ) (9723773030654,9724161149377)⟩⟩]))

private theorem secondRLChecked : secondRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2176376408239,2191514303292), powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813)⟩ ![
    ⟨⟨powerIntervalFromScaled (17982474031/12848736000:ℚ) (20879302610333,20949606939353), powerIntervalFromScaled (49869579059/34263296000:ℚ) (22750155832301,22835705917444)⟩,⟨powerIntervalFromScaled (640381638286294803/1000000000000000000:ℚ) (5224621023208,5229456315389), powerIntervalFromScaled (910452800563696209/1000000000000000000:ℚ) (8722752013097,8724450620673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/214145600:ℚ) (20414502247811,20481135977821), powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179)⟩,⟨powerIntervalFromScaled (593901602034094803/1000000000000000000:ℚ) (4681529700508,4686595269830), powerIntervalFromScaled (867446077437196209/1000000000000000000:ℚ) (8129104568064,8131504204738)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/1606092000:ℚ) (22307895928715,22389775807995), powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170)⟩,⟨powerIntervalFromScaled (783240970124494803/1000000000000000000:ℚ) (7005607571850,7009160930490), powerIntervalFromScaled (1067697544736296209/1000000000000000000:ℚ) (10999660069283,11001155661326)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2820132794828,2836405596813), powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813)⟩ ![
    ⟨⟨powerIntervalFromScaled (49869579059/34263296000:ℚ) (22750155832301,22835705917444), powerIntervalFromScaled (304966419283/205579776000:ℚ) (23718371888199,23812094123636)⟩,⟨powerIntervalFromScaled (787259957390413803/1000000000000000000:ℚ) (7058030541633,7061535475765), powerIntervalFromScaled (233873964305910317/250000000000000000:ℚ) (9074422116375,9075678055121)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/205579776:ℚ) (22323628930388,22405638686179), powerIntervalFromScaled (296642737/201548800:ℚ) (23313054078475,23403332676523)⟩,⟨powerIntervalFromScaled (744607267199113803/1000000000000000000:ℚ) (6507985432302,6511970035216), powerIntervalFromScaled (223654928128085317/250000000000000000:ℚ) (8502674818907,8504640236070)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267742389/1511616000:ℚ) (24309353047736,24408153359170), powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541)⟩,⟨powerIntervalFromScaled (943179678933913803/1000000000000000000:ℚ) (9183193186917,9184308245884), powerIntervalFromScaled (274898199553535317/250000000000000000:ℚ) (11480839707520,11483102259397)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3176347211725,3192948645813), powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446)⟩ ![
    ⟨⟨powerIntervalFromScaled (304966419283/205579776000:ℚ) (23718371888199,23812094123636), powerIntervalFromScaled (77678841053/51394944000:ℚ) (24708553703720,24810821740666)⟩,⟨powerIntervalFromScaled (420637648814779513/500000000000000000:ℚ) (7774336126303,7777125517631), powerIntervalFromScaled (39807947013903339/40000000000000000:ℚ) (9930139627961,9930238824496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/201548800:ℚ) (23313054078475,23403332676523), powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788)⟩,⟨powerIntervalFromScaled (400371758328579513/500000000000000000:ℚ) (7234799577357,7238137163085), powerIntervalFromScaled (38263783222391339/40000000000000000:ℚ) (9374063212935,9374926639587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78586454911/51394944000:ℚ) (25345203847945,25453063533541), powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263)⟩,⟨powerIntervalFromScaled (501979246802079513/500000000000000000:ℚ) (10057629852128,10057712323351), powerIntervalFromScaled (46652299412291339/40000000000000000:ℚ) (12507849211745,12511843710138)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3555789459034,3572541134446), powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102)⟩ ![
    ⟨⟨powerIntervalFromScaled (77678841053/51394944000:ℚ) (24708553703720,24810821740666), powerIntervalFromScaled (105488103047/68526592000:ℚ) (25720779363489,25831972368815)⟩,⟨powerIntervalFromScaled (447431243467811281/500000000000000000:ℚ) (8506036012378,8507997415049), powerIntervalFromScaled (527262207687847427/500000000000000000:ℚ) (10802814782286,10804005217484)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3856355581/2569747200:ℚ) (24325837877328,24424780792788), powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931)⟩,⟨powerIntervalFromScaled (428295452148211281/500000000000000000:ℚ) (7981350948776,7983915644444), powerIntervalFromScaled (509167362793647427/500000000000000000:ℚ) (10267794518960,10268181724649)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6672472383/4282912000:ℚ) (26404583293989,26521909840263), powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501)⟩,⟨powerIntervalFromScaled (532232722981261281/500000000000000000:ℚ) (10951260234067,10952680324647), powerIntervalFromScaled (616402687322147427/500000000000000000:ℚ) (13558455173544,13564346202136)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (3958699134170,3975408875102), powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687)⟩ ![
    ⟨⟨powerIntervalFromScaled (105488103047/68526592000:ℚ) (25720779363489,25831972368815), powerIntervalFromScaled (32221325407/20557977600:ℚ) (26755125790400,26875628379817)⟩,⟨powerIntervalFromScaled (948004881177282697/1000000000000000000:ℚ) (9251705380221,9252730760034), powerIntervalFromScaled (111345429532048327/100000000000000000:ℚ) (11691954590227,11694562812125)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15722065061/10278988800:ℚ) (25362066670776,25470075470931), powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423)⟩,⟨powerIntervalFromScaled (912133611905982697/1000000000000000000:ℚ) (8746218310961,8747887999506), powerIntervalFromScaled (107982223088108327/100000000000000000:ℚ) (11181817103737,11183599569571)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81552882281/51394944000:ℚ) (27487575125734,27614781961501), powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957)⟩,⟨powerIntervalFromScaled (1124684457401782697/1000000000000000000:ℚ) (11863872294230,11866766036085), powerIntervalFromScaled (129906828333448327/100000000000000000:ℚ) (14631298796968,14639246658189)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4385306427483,4401768705687), powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695)⟩ ![
    ⟨⟨powerIntervalFromScaled (32221325407/20557977600:ℚ) (26755125790400,26875628379817), powerIntervalFromScaled (216725151023/137053184000:ℚ) (27280618021652,27405921318983)⟩,⟨powerIntervalFromScaled (205279721932401309/200000000000000000:ℚ) (10386272588064,10386834302271), powerIntervalFromScaled (1118375511377469573/1000000000000000000:ℚ) (11767194823348,11769927562295)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2669784633/1713164800:ℚ) (26421825467842,26539307735423), powerIntervalFromScaled (32334058333/20557977600:ℚ) (26960554829247,27082928533507)⟩,⟨powerIntervalFromScaled (198613715481241309/200000000000000000:ℚ) (9899195421801,9899338333614), powerIntervalFromScaled (1086076232829869573/1000000000000000000:ℚ) (11276139779749,11278072462623)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41518047983/25697472000:ℚ) (28594261835726,28731768259957), powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796)⟩,⟨powerIntervalFromScaled (242062442838921309/200000000000000000:ℚ) (13200125485531,13205356115271), powerIntervalFromScaled (1307716528358769573/1000000000000000000:ℚ) (14773192129416,14781420632359)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/64:ℚ) (4607566240363,4623823651695), powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800)⟩ ![
    ⟨⟨powerIntervalFromScaled (216725151023/137053184000:ℚ) (27280618021652,27405921318983), powerIntervalFromScaled (327962198999/205579776000:ℚ) (27811668783549,27941870956751)⟩,⟨powerIntervalFromScaled (5266179347472519/5000000000000000:ℚ) (10783619839411,10784780790712), powerIntervalFromScaled (1146906458315604853/1000000000000000000:ℚ) (12206360139177,12209833245910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32334058333/20557977600:ℚ) (26960554829247,27082928533507), powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842)⟩,⟨powerIntervalFromScaled (5106147751270019/5000000000000000:ℚ) (10310277650898,10310727207270), powerIntervalFromScaled (1115976087324704853/1000000000000000000:ℚ) (11730491304525,11733163215673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167555405617/102789888000:ℚ) (29156516217997,29299331488796), powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765)⟩,⟨powerIntervalFromScaled (6204128445645019/5000000000000000:ℚ) (13686946938072,13693078092660), powerIntervalFromScaled (1340014944817004853/1000000000000000000:ℚ) (15306882623193,15316183974729)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4835832914859,4851829249800), powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464)⟩ ![
    ⟨⟨powerIntervalFromScaled (327962198999/205579776000:ℚ) (27811668783549,27941870956751), powerIntervalFromScaled (661673342927/411159552000:ℚ) (28348287381297,28483487261501)⟩,⟨powerIntervalFromScaled (134994390620833523/125000000000000000:ℚ) (11183818832445,11185604474430), powerIntervalFromScaled (1175326684174365429/1000000000000000000:ℚ) (12648786652517,12653028464972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3263070107/2055797760:ℚ) (27505197987983,27632567246842), powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296)⟩,⟨powerIntervalFromScaled (131163505676258523/125000000000000000:ℚ) (10725174517573,10726245996496), powerIntervalFromScaled (1145801445753865429/1000000000000000000:ℚ) (12189257719135,12192701565724)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28173103217/17131648000:ℚ) (29724724709961,29872955821765), powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855)⟩,⟨powerIntervalFromScaled (158907589700983523/125000000000000000:ℚ) (14177968379108,14185032906141), powerIntervalFromScaled (1372243153209765429/1000000000000000000:ℚ) (15845273576261,15855684186835)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/64:ℚ) (5070132915653,5085810403464), powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364)⟩ ![
    ⟨⟨powerIntervalFromScaled (661673342927/411159552000:ℚ) (28348287381297,28483487261501), powerIntervalFromScaled (13904630997/8565824000:ℚ) (28890483054271,29030780131956)⟩,⟨powerIntervalFromScaled (276638636822715771/250000000000000000:ℚ) (11586719035289,11589154261971), powerIntervalFromScaled (1203634194430326843/1000000000000000000:ℚ) (13094319522139,13099357794784)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10975781269/6852659200:ℚ) (28055765214528,28188234877296), powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012)⟩,⟨powerIntervalFromScaled (269325582653490771/250000000000000000:ℚ) (11143882087460,11145604458593), powerIntervalFromScaled (1175550415935926843/1000000000000000000:ℚ) (12652289038438,12656537025496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (170521832987/102789888000:ℚ) (30298897290199,30452651951855), powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256)⟩,⟨powerIntervalFromScaled (325403884545265771/250000000000000000:ℚ) (14673047599486,14681077829558), powerIntervalFromScaled (1404399230960326843/1000000000000000000:ℚ) (16388218930104,16399774676800)⟩⟩]))

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5310492251032,5325791581364), powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993)⟩ ![
    ⟨⟨powerIntervalFromScaled (13904630997/8565824000:ℚ) (28890483054271,29030780131956), powerIntervalFromScaled (134634246557/82231910400:ℚ) (29438264977051,29583759398271)⟩,⟨powerIntervalFromScaled (1133032348254543383/1000000000000000000:ℚ) (11992173531972,11995282679005), powerIntervalFromScaled (153978379896309049/125000000000000000:ℚ) (13542807404002,13548669308551)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1284873600:ℚ) (28612266704009,28749942347012), powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693)⟩,⟨powerIntervalFromScaled (1105210713228343383/1000000000000000000:ℚ) (11566257383959,11568659132275), powerIntervalFromScaled (150652643664084049/125000000000000000:ℚ) (13119438986871,13124522816875)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10750315417/6424368000:ℚ) (30879043866620,31038430497256), powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525)⟩,⟨powerIntervalFromScaled (1331888429489443383/1000000000000000000:ℚ) (15172045615772,15181073362846), powerIntervalFromScaled (179560162449484049/125000000000000000:ℚ) (16935575761423,16948311987793)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (49/64:ℚ) (5556936490233,5571796833993), powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304)⟩ ![
    ⟨⟨powerIntervalFromScaled (134634246557/82231910400:ℚ) (29438264977051,29583759398271), powerIntervalFromScaled (19968240521/12092928000:ℚ) (29991642260421,30142434823092)⟩,⟨powerIntervalFromScaled (144923347319962153/125000000000000000:ℚ) (12400038826579,12403845672642), powerIntervalFromScaled (1259903311242114823/1000000000000000000:ℚ) (13994102268430,14000814394744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33520629281/20557977600:ℚ) (29174712577419,29317700499693), powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861)⟩,⟨powerIntervalFromScaled (141628942324562153/125000000000000000:ℚ) (11992161067197,11995270193206), powerIntervalFromScaled (1234811839119014823/1000000000000000000:ℚ) (13590564783572,13596515656233)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57829420119/34263296000:ℚ) (31465174277570,31630302002525), powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727)⟩,⟨powerIntervalFromScaled (170259713576449653/125000000000000000:ℚ) (15674826500534,15684883062452), powerIntervalFromScaled (1468487522905614823/1000000000000000000:ℚ) (17487204122152,17501155638192)⟩⟩])

private theorem secondRRRLLLChecked : secondRRRLLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (25/32:ℚ) (5809490779771,5823849809304), powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464)⟩ ![
    ⟨⟨powerIntervalFromScaled (19968240521/12092928000:ℚ) (29991642260421,30142434823092), powerIntervalFromScaled (228223040881/137053184000:ℚ) (30550623952361,30706816102593)⟩,⟨powerIntervalFromScaled (148202015782369023/125000000000000000:ℚ) (12810174664072,12814702432413), powerIntervalFromScaled (1287861144515304101/1000000000000000000:ℚ) (14448059232440,14455647589586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5636212003/3426329600:ℚ) (29743112882820,29891520101861), powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080)⟩,⟨powerIntervalFromScaled (145095398562356523/125000000000000000:ℚ) (12421457222257,12425301242415), powerIntervalFromScaled (1264320718664004101/1000000000000000000:ℚ) (14065526946318,14072375558546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (87485737021/51394944000:ℚ) (32057298292914,32228276939727), powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543)⟩,⟨powerIntervalFromScaled (174022716188531523/125000000000000000:ℚ) (16181257226278,16192373385397), powerIntervalFromScaled (1500416105210304101/1000000000000000000:ℚ) (18042966892020,18058167974295)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (51/64:ℚ) (6068179858851,6081973767464), powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323)⟩ ![
    ⟨⟨powerIntervalFromScaled (228223040881/137053184000:ℚ) (30550623952361,30706816102593), powerIntervalFromScaled (275017438043/164463820800:ℚ) (30832219262099,30991149449975)⟩,⟨powerIntervalFromScaled (1226702565008336613/1000000000000000000:ℚ) (13460937466756,13466647414883), powerIntervalFromScaled (1287122370494731581/1000000000000000000:ℚ) (14436005466472,14443570290931)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6822782951/4111595520:ℚ) (30317477596499,30471411844080), powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036)⟩,⟨powerIntervalFromScaled (1203387929422136613/1000000000000000000:ℚ) (13090422810886,13095454022515), powerIntervalFromScaled (1264371234300831581/1000000000000000000:ℚ) (14066344386206,14073194563491)⟩⟩,
    ⟨⟨powerIntervalFromScaled (176454687727/102789888000:ℚ) (32655425615090,32832365709543), powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644)⟩,⟨powerIntervalFromScaled (1437182731281236613/1000000000000000000:ℚ) (16947605629277,16960368087511), powerIntervalFromScaled (1501678026761631581/1000000000000000000:ℚ) (18065043832333,18080295062619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/128:ℚ) (6199832567695,6213319531323), powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781)⟩ ![
    ⟨⟨powerIntervalFromScaled (275017438043/164463820800:ℚ) (30832219262099,30991149449975), powerIntervalFromScaled (172604516893/102789888000:ℚ) (31115219038998,31276912867481)⟩,⟨powerIntervalFromScaled (1239878246258041411/1000000000000000000:ℚ) (13671748437142,13677851098459), powerIntervalFromScaled (260170473584340509/200000000000000000:ℚ) (14660535549957,14668541076371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22841490749/13705318400:ℚ) (30606899704689,30763638088036), powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153)⟩,⟨powerIntervalFromScaled (1217346290517041411/1000000000000000000:ℚ) (13311860085222,13317295166425), powerIntervalFromScaled (255779943077780509/200000000000000000:ℚ) (14302057901973,14309362190439)⟩⟩,
    ⟨⟨powerIntervalFromScaled (354392589139/205579776000:ℚ) (32956743530070,33136706012644), powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359)⟩,⟨powerIntervalFromScaled (1452330673055141411/1000000000000000000:ℚ) (17208049651612,17221383003515), powerIntervalFromScaled (303483789081900509/200000000000000000:ℚ) (18341134041267,18357015656964)⟩⟩]))

private theorem secondRRRLLRChecked : secondRRRLLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRRLL : SmallRowFastTree := .split secondRRRLLL secondRRRLLR

private theorem secondRRRLLChecked : secondRRRLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRRLLLChecked secondRRRLLRChecked

private def secondRRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6333028073918,6346191594781), powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372)⟩ ![
    ⟨⟨powerIntervalFromScaled (172604516893/102789888000:ℚ) (31115219038998,31276912867481), powerIntervalFromScaled (462195026691/274106368000:ℚ) (31399624396812,31564107548884)⟩,⟨powerIntervalFromScaled (313255484669967983/250000000000000000:ℚ) (13883064628398,13889565608004), powerIntervalFromScaled (657275756010370529/500000000000000000:ℚ) (14885637247447,14894089533247)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/5139494400:ℚ) (30897816624110,31057386342153), powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918)⟩,⟨powerIntervalFromScaled (307820424297767983/250000000000000000:ℚ) (13534087504202,13539933190256), powerIntervalFromScaled (646703274662070529/500000000000000000:ℚ) (14538637809158,14546403462889)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14828158451/8565824000:ℚ) (33259565880145,33442578642359), powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177)⟩,⟨powerIntervalFromScaled (366864155698642983/250000000000000000:ℚ) (17469350567516,17483262356512), powerIntervalFromScaled (766569622525020529/500000000000000000:ℚ) (18618164958402,18634685081904)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/128:ℚ) (6467769361715,6480592762372), powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871)⟩ ![
    ⟨⟨powerIntervalFromScaled (462195026691/274106368000:ℚ) (31399624396812,31564107548884), powerIntervalFromScaled (696167012501/411159552000:ℚ) (31685436445549,31852734683986)⟩,⟨powerIntervalFromScaled (1266133439838474201/1000000000000000000:ℚ) (14094869540926,14101774374541), powerIntervalFromScaled (265643917049472233/200000000000000000:ℚ) (15111293591369,15120198622496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (69117757721/41115955200:ℚ) (31190229582115,31352657921918), powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286)⟩,⟨powerIntervalFromScaled (1245193958368774201/1000000000000000000:ℚ) (13757089176740,13763352142143), powerIntervalFromScaled (261578306135472233/200000000000000000:ℚ) (14776067839110,14784302049944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (357359016509/205579776000:ℚ) (33563893859609,33749984879177), powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324)⟩,⟨powerIntervalFromScaled (1482560386118174201/1000000000000000000:ℚ) (17731492672497,17745990377389), powerIntervalFromScaled (309767743356232233/200000000000000000:ℚ) (18896120473240,18913287160876)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/64:ℚ) (6604059392412,6616525816871), powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665)⟩ ![
    ⟨⟨powerIntervalFromScaled (696167012501/411159552000:ℚ) (31685436445549,31852734683986), powerIntervalFromScaled (1398082969931/822319104000:ℚ) (31972656291492,32142795458648)⟩,⟨powerIntervalFromScaled (255842509867159523/200000000000000000:ℚ) (14307146842260,14314460996348), powerIntervalFromScaled (335464093060472793/250000000000000000:ℚ) (15337487779078,15346851470082)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11569066743/6852659200:ℚ) (31484139801777,31649454138286), powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722)⟩,⟨powerIntervalFromScaled (251816576991719523/200000000000000000:ℚ) (13980849384251,13987536242781), powerIntervalFromScaled (330588614037322793/250000000000000000:ℚ) (15014331892785,15023041790347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10554183241/6046464000:ℚ) (33869728658736,34058925999324), powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794)⟩,⟨powerIntervalFromScaled (299528354130899523/200000000000000000:ℚ) (17994460412318,18009551447352), powerIntervalFromScaled (391129288464122793/250000000000000000:ℚ) (19174984623666,19192805865744)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/128:ℚ) (6741901104856,6753993519665), powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121)⟩ ![
    ⟨⟨powerIntervalFromScaled (1398082969931/822319104000:ℚ) (31972656291492,32142795458648), powerIntervalFromScaled (23397198581/13705318400:ℚ) (32261285037232,32434291054822)⟩,⟨powerIntervalFromScaled (1292259068771695951/1000000000000000000:ℚ) (14519880363248,14527609235144), powerIntervalFromScaled (169432707473586717/125000000000000000:ℚ) (15564203169179,15574031363319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13942208639/8223191040:ℚ) (31779548501926,31947776297722), powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229)⟩,⟨powerIntervalFromScaled (1272948289815095951/1000000000000000000:ℚ) (14205352576278,14212469881050), powerIntervalFromScaled (167099390566174217/125000000000000000:ℚ) (15253414036503,15262606688238)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120108481293/68526592000:ℚ) (34177071463802,34369403274794), powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385)⟩,⟨powerIntervalFromScaled (1512700586002695951/1000000000000000000:ℚ) (18258238379588,18273930094519), powerIntervalFromScaled (197521793955624217/125000000000000000:ℚ) (19454741592667,19473225313508)⟩⟩]))

private theorem secondRRRLRLChecked : secondRRRLRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/32:ℚ) (6881297415796,6892998611121), powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939)⟩ ![
    ⟨⟨powerIntervalFromScaled (23397198581/13705318400:ℚ) (32261285037232,32434291054822), powerIntervalFromScaled (1409580859789/822319104000:ℚ) (32551323781695,32727222650577)⟩,⟨powerIntervalFromScaled (1305272801707419909/1000000000000000000:ℚ) (14733054094411,14741203012453), powerIntervalFromScaled (342258809193950219/250000000000000000:ℚ) (15791423277967,15801721747320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17501921483/10278988800:ℚ) (32076456897178,32247625702229), powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386)⟩,⟨powerIntervalFromScaled (1286789987702019909/1000000000000000000:ℚ) (14430583366279,14438137609809), powerIntervalFromScaled (337803334164175219/250000000000000000:ℚ) (15493298497893,15502980909109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (90452164391/51394944000:ℚ) (34485923457119,34681417973385), powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724)⟩,⟨powerIntervalFromScaled (1527736643696119909/1000000000000000000:ℚ) (18522811310512,18539110990671), powerIntervalFromScaled (398952526897625219/250000000000000000:ℚ) (19735375705140,19754529763123)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/128:ℚ) (7022251220255,7033543810939), powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496)⟩ ![
    ⟨⟨powerIntervalFromScaled (1409580859789/822319104000:ℚ) (32551323781695,32727222650577), powerIntervalFromScaled (707664902359/411159552000:ℚ) (32842773620165,33021591420129)⟩,⟨powerIntervalFromScaled (41195423550922643/31250000000000000:ℚ) (14946652182423,14955226406084), powerIntervalFromScaled (276515378831192781/200000000000000000:ℚ) (16019131776018,16029906221583)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23434776223/13705318400:ℚ) (32374866197973,32549003649386), powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383)⟩,⟨powerIntervalFromScaled (40643993601791393/31250000000000000:ℚ) (14656526527605,14664524141877), powerIntervalFromScaled (273121779076272781/200000000000000000:ℚ) (15733969661988,15744148775893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (363291871249/205579776000:ℚ) (34796285817063,34994971358724), powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302)⟩,⟨powerIntervalFromScaled (48210929911447643/31250000000000000:ℚ) (18788164081745,18805078948107), powerIntervalFromScaled (322284844234652781/200000000000000000:ℚ) (20016871424835,20036703612437)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/64:ℚ) (7164765391891,7175631818496), powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181)⟩ ![
    ⟨⟨powerIntervalFromScaled (707664902359/411159552000:ℚ) (32842773620165,33021591420129), powerIntervalFromScaled (473692916549/274106368000:ℚ) (33135635644314,33317398533870)⟩,⟨powerIntervalFromScaled (1331201131914391811/1000000000000000000:ℚ) (15160658926724,15169663646747), powerIntervalFromScaled (1396086424908843821/1000000000000000000:ℚ) (16247312484894,16258568536707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2076499159/1209292800:ℚ) (32674777610600,32851911432383), powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049)⟩,⟨powerIntervalFromScaled (1314401530957891811/1000000000000000000:ℚ) (14883166989614,14891614346146), powerIntervalFromScaled (1379981605526743821/1000000000000000000:ℚ) (15975412067461,15986094765209)⟩⟩,
    ⟨⟨powerIntervalFromScaled (60795847489/34263296000:ℚ) (35108159718103,35310064690302), powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503)⟩,⟨powerIntervalFromScaled (1557739741708191811/1000000000000000000:ℚ) (19054281707354,19071818916613), powerIntervalFromScaled (1627016493872143821/1000000000000000000:ℚ) (20299213351389,20319731395234)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/128:ℚ) (7308842783344,7319265313181), powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727)⟩ ![
    ⟨⟨powerIntervalFromScaled (473692916549/274106368000:ℚ) (33135635644314,33317398533870), powerIntervalFromScaled (89176730911/51394944000:ℚ) (33429910942230,33614645158394)⟩,⟨powerIntervalFromScaled (1344115345793790937/1000000000000000000:ℚ) (15375058776251,15384499114785), powerIntervalFromScaled (88097726500280029/62500000000000000:ℚ) (16475949373977,16487692591226)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70897614143/41115955200:ℚ) (32976192337235,33156350340049), powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889)⟩,⟨powerIntervalFromScaled (1328171015085890937/1000000000000000000:ℚ) (15110489833942,15119393243859), powerIntervalFromScaled (87145704615873779/62500000000000000:ℚ) (16217610403025,16228803503770)⟩⟩,
    ⟨⟨powerIntervalFromScaled (366258298619/205579776000:ℚ) (35421546330833,35626699223503), powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633)⟩,⟨powerIntervalFromScaled (1572706414445690937/1000000000000000000:ℚ) (19321149335891,19339315980536), powerIntervalFromScaled (102661670570523779/62500000000000000:ℚ) (20582386217480,20603597778390)⟩⟩]))

private theorem secondRRRLRRChecked : secondRRRLRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRLR : SmallRowFastTree := .split secondRRRLRL secondRRRLRR

private theorem secondRRRLRChecked : secondRRRLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRLRLChecked secondRRRLRRChecked

private def secondRRRL : SmallRowFastTree := .split secondRRRLL secondRRRLR

private theorem secondRRRLChecked : secondRRRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRLLChecked secondRRRLRChecked

private def secondRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7454486226583,7464446954727), powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528)⟩ ![
    ⟨⟨powerIntervalFromScaled (89176730911/51394944000:ℚ) (33429910942230,33614645158394), powerIntervalFromScaled (286515327901/164463820800:ℚ) (33725600598441,33913332456525)⟩,⟨powerIntervalFromScaled (169624500790241371/125000000000000000:ℚ) (15589836326299,15599717337046), powerIntervalFromScaled (1423008288366961673/1000000000000000000:ℚ) (16705026557407,16717262428546)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/171316480:ℚ) (33279111575969,33462321656889), powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117)⟩,⟨powerIntervalFromScaled (167739508711978871/125000000000000000:ℚ) (15338480290914,15347846005023), powerIntervalFromScaled (1408657709026161673/1000000000000000000:ℚ) (16460549503959,16472259764897)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/12848736000:ℚ) (35736446821995,35944876209633), powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952)⟩,⟨powerIntervalFromScaled (198456199287303871/125000000000000000:ℚ) (19588752247560,19607555355945), powerIntervalFromScaled (1658134732309661673/1000000000000000000:ℚ) (20866374886062,20888287559109)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/128:ℚ) (7601698533242,7611179383528), powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949)⟩ ![
    ⟨⟨powerIntervalFromScaled (286515327901/164463820800:ℚ) (33725600598441,33913332456525), powerIntervalFromScaled (239720930739/137053184000:ℚ) (34022705693938,34213461587346)⟩,⟨powerIntervalFromScaled (1369842926342902219/1000000000000000000:ℚ) (15804976315493,15815302983844), powerIntervalFromScaled (718210108419716451/500000000000000000:ℚ) (16934528291126,16947262234001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (71490899617/41115955200:ℚ) (33583536520837,33769826663117), powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685)⟩,⟨powerIntervalFromScaled (1355636518582502219/1000000000000000000:ℚ) (15567123736099,15576957944963), powerIntervalFromScaled (711480360786666451/500000000000000000:ℚ) (16704214348745,16716448465175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (123074908663/68526592000:ℚ) (36052862354512,36264596895952), powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701)⟩,⟨powerIntervalFromScaled (1602569101950002219/1000000000000000000:ℚ) (19857075851491,19876522387924), powerIntervalFromScaled (836830155337466451/500000000000000000:ℚ) (21151164347693,21173785662250)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/64:ℚ) (7750482494937,7759465220949), powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631)⟩ ![
    ⟨⟨powerIntervalFromScaled (239720930739/137053184000:ℚ) (34022705693938,34213461587346), powerIntervalFromScaled (1444074529363/822319104000:ℚ) (34321227306209,34515033706224)⟩,⟨powerIntervalFromScaled (1382655920458581761/1000000000000000000:ℚ) (16020463622849,16031240866036), powerIntervalFromScaled (1449799210150849447/1000000000000000000:ℚ) (17164438970051,17177676332015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35893771177/20557977600:ℚ) (33889468361853,34078866634685), powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318)⟩,⟨powerIntervalFromScaled (1369332187250081761/1000000000000000000:ℚ) (15796405686985,15806714521007), powerIntervalFromScaled (1437240123860249447/1000000000000000000:ℚ) (16948590055875,16961354661252)⟩⟩,
    ⟨⟨powerIntervalFromScaled (185353969837/102789888000:ℚ) (36370794087512,36585862525701), powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132)⟩,⟨powerIntervalFromScaled (1617464759815981761/1000000000000000000:ℚ) (20126105683100,20146202547913), powerIntervalFromScaled (1689163273341649447/1000000000000000000:ℚ) (21436739717977,21460077137779)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/128:ℚ) (7900840883594,7909307069631), powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790)⟩ ![
    ⟨⟨powerIntervalFromScaled (1444074529363/822319104000:ℚ) (34321227306209,34515033706224), powerIntervalFromScaled (362455868573/205579776000:ℚ) (34621166509254,34818049964837)⟩,⟨powerIntervalFromScaled (139543480499831549/100000000000000000:ℚ) (16236283264970,16247515932207), powerIntervalFromScaled (731572535440844107/500000000000000000:ℚ) (17394743125304,17408489183348)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24028061697/13705318400:ℚ) (34196908285039,34389442843318), powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541)⟩,⟨powerIntervalFromScaled (138300290288131549/100000000000000000:ℚ) (16026311799779,16037101329277), powerIntervalFromScaled (725747865026044107/500000000000000000:ℚ) (17193661880712,17206963546707)⟩⟩,
    ⟨⟨powerIntervalFromScaled (372191153359/205579776000:ℚ) (36690243176360,36908674338132), powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537)⟩,⟨powerIntervalFromScaled (163233639201341549/100000000000000000:ℚ) (20395827401532,20416581431172), powerIntervalFromScaled (852321715625844107/500000000000000000:ℚ) (21723086235054,21747147158254)⟩⟩]))

private theorem secondRRRRLLChecked : secondRRRRLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (29/32:ℚ) (8052776451753,8060707513790), powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499)⟩ ![
    ⟨⟨powerIntervalFromScaled (362455868573/205579776000:ℚ) (34621166509254,34818049964837), powerIntervalFromScaled (28540635671/16123904000:ℚ) (34922524373620,35122511511204)⟩,⟨powerIntervalFromScaled (1408179397988617269/1000000000000000000:ℚ) (16452420393309,16464113265947), powerIntervalFromScaled (1476457603432665943/1000000000000000000:ℚ) (17625425421573,17639685382454)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18095206957/10278988800:ℚ) (34505857472451,34701556556541), powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717)⟩,⟨powerIntervalFromScaled (1396648494308317269/1000000000000000000:ℚ) (16256827866327,16268104101620), powerIntervalFromScaled (1465727356083965943/1000000000000000000:ℚ) (17439415212525,17453260449087)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31139530587/17131648000:ℚ) (37011210772680,37233033568537), powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277)⟩,⟨powerIntervalFromScaled (1647183824331217269/1000000000000000000:ℚ) (20666226787206,20687644754315), powerIntervalFromScaled (1720100597139965943/1000000000000000000:ℚ) (22010189257203,22034981016434)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/128:ℚ) (8206291932869,8213669119499), powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977)⟩ ![
    ⟨⟨powerIntervalFromScaled (28540635671/16123904000:ℚ) (34922524373620,35122511511204), powerIntervalFromScaled (29226427283/16446382080:ℚ) (35225301966417,35428419489703)⟩,⟨powerIntervalFromScaled (1420889519124078687/1000000000000000000:ℚ) (16668860291548,16681018083223), powerIntervalFromScaled (1489736613992595739/1000000000000000000:ℚ) (17856470654546,17871249654914)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14535494113/8223191040:ℚ) (34816317102214,35015209037717), powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070)⟩,⟨powerIntervalFromScaled (1410268791983478687/1000000000000000000:ℚ) (16487939811136,16499708702632), powerIntervalFromScaled (1479934819629295739/1000000000000000000:ℚ) (17685835571591,17700230827010)⟩⟩,
    ⟨⟨powerIntervalFromScaled (375157580729/205579776000:ℚ) (37333698024387,37558941448277), powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807)⟩,⟨powerIntervalFromScaled (1662006884200778687/1000000000000000000:ℚ) (20937289739419,20959378352921), powerIntervalFromScaled (1735534585502995739/1000000000000000000:ℚ) (22298034260507,22323564122945)⟩⟩])

private theorem secondRRRRLRLChecked : secondRRRRLRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (59/64:ℚ) (8361390041614,8368194434977), powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384)⟩ ![
    ⟨⟨powerIntervalFromScaled (29226427283/16446382080:ℚ) (35225301966417,35428419489703), powerIntervalFromScaled (976130557743/548212736000:ℚ) (35377223493518,35581916247634)⟩,⟨powerIntervalFromScaled (180298528718865213/125000000000000000:ℚ) (17036965617471,17049923312311), powerIntervalFromScaled (743798015580315417/500000000000000000:ℚ) (17819162515872,17833857413183)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12162352217/6852659200:ℚ) (35128288348547,35330401546070), powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823)⟩,⟨powerIntervalFromScaled (179085858495490213/125000000000000000:ℚ) (16870545860423,16883140496901), powerIntervalFromScaled (739130988339765417/500000000000000000:ℚ) (17656764980920,17671095092963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (188320397207/102789888000:ℚ) (37657706075709,37886399204807), powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388)⟩,⟨powerIntervalFromScaled (210703580085015213/125000000000000000:ℚ) (21371524038957,21394697442599), powerIntervalFromScaled (867237686668015417/500000000000000000:ℚ) (22278242550740,22303721491541)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (237/256:ℚ) (8439533424615,8446044275384), powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863)⟩ ![
    ⟨⟨powerIntervalFromScaled (976130557743/548212736000:ℚ) (35377223493518,35581916247634), powerIntervalFromScaled (1467070309079/822319104000:ℚ) (35529500351350,35735775041106)⟩,⟨powerIntervalFromScaled (1448757142448170353/1000000000000000000:ℚ) (17146496838873,17159694755026), powerIntervalFromScaled (298833951870038213/200000000000000000:ℚ) (17933813271756,17948766979013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8602639373/4837171200:ℚ) (35284841193811,35488575702823), powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721)⟩,⟨powerIntervalFromScaled (1439518912477470353/1000000000000000000:ℚ) (16987691428665,17000541384533), powerIntervalFromScaled (297061157782338213/200000000000000000:ℚ) (17779272981349,17793878079991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (754764802513/411159552000:ℚ) (37820280757797,38050709669388), powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707)⟩,⟨powerIntervalFromScaled (1693062868876070353/1000000000000000000:ℚ) (21508761137555,21532280019581), powerIntervalFromScaled (348426612282058213/200000000000000000:ℚ) (22421452425834,22447300394163)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (119/128:ℚ) (8518073474158,8524285990863), powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042)⟩ ![
    ⟨⟨powerIntervalFromScaled (1467070309079/822319104000:ℚ) (35529500351350,35735775041106), powerIntervalFromScaled (2939889563087/1644638208000:ℚ) (35682132672348,35889996012156)⟩,⟨powerIntervalFromScaled (727558680745504351/500000000000000000:ℚ) (17256097189209,17269536479839), powerIntervalFromScaled (750367486804138249/500000000000000000:ℚ) (18048544602753,18063758351214)⟩⟩,
    ⟨⟨powerIntervalFromScaled (73270756039/41115955200:ℚ) (35441772381794,35647135336721), powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018)⟩,⟨powerIntervalFromScaled (723172282267704351/500000000000000000:ℚ) (17104980025700,17118086770048), powerIntervalFromScaled (746171716397238249/500000000000000000:ℚ) (17901937717593,17916819364223)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126041336033/68526592000:ℚ) (37983236067218,38215408061707), powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112)⟩,⟨powerIntervalFromScaled (850245466538904351/500000000000000000:ℚ) (21646158293642,21670024311820), powerIntervalFromScaled (874892412901938249/500000000000000000:ℚ) (22564837606309,22591056364910)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (239/256:ℚ) (8597010524418,8602919895042), powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481)⟩ ![
    ⟨⟨powerIntervalFromScaled (2939889563087/1644638208000:ℚ) (35682132672348,35889996012156), powerIntervalFromScaled (61367468917/34263296000:ℚ) (35835120588737,36044579302598)⟩,⟨powerIntervalFromScaled (1461468864875858111/1000000000000000000:ℚ) (17365764871859,17379446681683), powerIntervalFromScaled (753645825215853279/500000000000000000:ℚ) (18163354660593,18178829672841)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9789210321/5482127360:ℚ) (35599082058190,35806080604018), powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715)⟩,⟨powerIntervalFromScaled (1453163803460058111/1000000000000000000:ℚ) (17222409935784,17235774930215), powerIntervalFromScaled (749687443121703279/500000000000000000:ℚ) (18024757430903,18039917179260)⟩⟩,
    ⟨⟨powerIntervalFromScaled (757731229883/411159552000:ℚ) (38146572145977,38380494534112), powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709)⟩,⟨powerIntervalFromScaled (1707912812238758111/1000000000000000000:ℚ) (21783713783261,21807928587394), powerIntervalFromScaled (878715322021403279/500000000000000000:ℚ) (22708396323581,22734987627073)⟩⟩]))

private theorem secondRRRRLRRChecked : secondRRRRLRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRRRLR : SmallRowFastTree := .split secondRRRRLRL secondRRRRLRR

private theorem secondRRRRLRChecked : secondRRRRLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRRRLRLChecked secondRRRRLRRChecked

private def secondRRRRL : SmallRowFastTree := .split secondRRRRLL secondRRRRLR

private theorem secondRRRRLChecked : secondRRRRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRLLChecked secondRRRRLRChecked

private def secondRRRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8676344908452,8681946300481), powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685)⟩ ![
    ⟨⟨powerIntervalFromScaled (61367468917/34263296000:ℚ) (35835120588737,36044579302598), powerIntervalFromScaled (590277490589/328927641600:ℚ) (35988464232531,36199525054024)⟩,⟨powerIntervalFromScaled (293562326139422247/200000000000000000:ℚ) (17475498097878,17489423563178), powerIntervalFromScaled (378459941605294103/250000000000000000:ℚ) (18278241604642,18293979094597)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9195924847/5139494400:ℚ) (35756770368451,35965411660715), powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560)⟩,⟨powerIntervalFromScaled (291995321733702247/200000000000000000:ℚ) (17339979450802,17353604149434), powerIntervalFromScaled (376600031818694103/250000000000000000:ℚ) (18147730370101,18163169766280)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47450902723/25697472000:ℚ) (38310289135852,38545969238709), powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368)⟩,⟨powerIntervalFromScaled (343065697081722247/200000000000000000:ℚ) (21921425889352,21945991121286), powerIntervalFromScaled (441267623438894103/250000000000000000:ℚ) (22852126815927,22879092410807)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (241/256:ℚ) (8756076958203,8761365518685), powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107)⟩ ![
    ⟨⟨powerIntervalFromScaled (590277490589/328927641600:ℚ) (35988464232531,36199525054024), powerIntervalFromScaled (1478568198937/822319104000:ℚ) (36142163735537,36354833407806)⟩,⟨powerIntervalFromScaled (1474145637146693717/1000000000000000000:ℚ) (17585295085938,17599465334569), powerIntervalFromScaled (1520379298281005893/1000000000000000000:ℚ) (18393203601841,18409204774768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (147431440289/82231910400:ℚ) (35914837457793,36125128662560), powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052)⟩,⟨powerIntervalFromScaled (1466782959672893717/1000000000000000000:ℚ) (17457686870201,17471572719674), powerIntervalFromScaled (1513419134005605893/1000000000000000000:ℚ) (18270854791518,18286575373975)⟩⟩,
    ⟨⟨powerIntervalFromScaled (253565885751/137053184000:ℚ) (38474387178397,38711832327368), powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721)⟩,⟨powerIntervalFromScaled (1722737931733293717/1000000000000000000:ℚ) (22059292901702,22084210195332), powerIntervalFromScaled (1772704352672505893/1000000000000000000:ℚ) (22996027328420,23023368953070)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (121/128:ℚ) (8836207004507,8841177860107), powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159)⟩ ![
    ⟨⟨powerIntervalFromScaled (1478568198937/822319104000:ℚ) (36142163735537,36354833407806), powerIntervalFromScaled (987628447601/548212736000:ℚ) (36296219229354,36510504505094)⟩,⟨powerIntervalFromScaled (1480470862513223729/1000000000000000000:ℚ) (17695154062254,17709570213657), powerIntervalFromScaled (1526910222818150117/1000000000000000000:ℚ) (18508238826641,18524504879157)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24621347171/13705318400:ℚ) (36073283471194,36285231765052), powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437)⟩,⟨powerIntervalFromScaled (1473582836078923729/1000000000000000000:ℚ) (17575530500904,17589678940390), powerIntervalFromScaled (1520431884652450117/1000000000000000000:ℚ) (18394128958909,18410132258463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (381090435469/205579776000:ℚ) (38638866414942,38878083951721), powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165)⟩,⟨powerIntervalFromScaled (1730141130453723729/1000000000000000000:ℚ) (22197313116876,22222584098149), powerIntervalFromScaled (1780332198625250117/1000000000000000000:ℚ) (23140096112881,23167815497571)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (243/256:ℚ) (8916735377107,8921383634159), powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220)⟩ ![
    ⟨⟨powerIntervalFromScaled (987628447601/548212736000:ℚ) (36296219229354,36510504505094), powerIntervalFromScaled (742158571933/411159552000:ℚ) (36450630845373,36666538486821)⟩,⟨powerIntervalFromScaled (74339364259050491/50000000000000000:ℚ) (17805073260518,17819736425726), powerIntervalFromScaled (1533432516941120717/1000000000000000000:ℚ) (18623345460930,18639877581013)⟩⟩,
    ⟨⟨powerIntervalFromScaled (148024725763/82231910400:ℚ) (36232108553398,36445721123437), powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715)⟩,⟨powerIntervalFromScaled (74018810879270491/50000000000000000:ℚ) (17693508657244,17707921118444), powerIntervalFromScaled (1527438357530520717/1000000000000000000:ℚ) (18517551143379,18533838683220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (763664084623/411159552000:ℚ) (38803726986595,39044724263165), powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860)⟩,⟨powerIntervalFromScaled (86876903045255491/50000000000000000:ℚ) (22335484838152,22361111125076), powerIntervalFromScaled (1787954009545020717/1000000000000000000:ℚ) (23284331427793,23312430294685)⟩⟩]))

private theorem secondRRRRRLLChecked : secondRRRRRLL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRRRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (61/64:ℚ) (8997662404657,9001983149220), powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642)⟩ ![
    ⟨⟨powerIntervalFromScaled (742158571933/411159552000:ℚ) (36450630845373,36666538486821), powerIntervalFromScaled (2974383232661/1644638208000:ℚ) (36605398714779,36822935493700)⟩,⟨powerIntervalFromScaled (746547441814687151/500000000000000000:ℚ) (17915050921828,17929962203479), powerIntervalFromScaled (1539946157659234767/1000000000000000000:ℚ) (18738521693966,18755321060967)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1483213685/822319104:ℚ) (36391312848911,36606596892715), powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635)⟩,⟨powerIntervalFromScaled (743581541991587151/500000000000000000:ℚ) (17811619660874,17826297568034), powerIntervalFromScaled (1534438531052734767/1000000000000000000:ℚ) (18641119623309,18657692919001)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63762274859/34263296000:ℚ) (38968969034239,39211753412860), powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731)⟩,⟨powerIntervalFromScaled (872464351257987151/500000000000000000:ℚ) (22473806375460,22499789578109), powerIntervalFromScaled (1795569763462334767/1000000000000000000:ℚ) (23428731538256,23457211601410)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (245/256:ℚ) (9078988414728,9082976712642), powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760)⟩ ![
    ⟨⟨powerIntervalFromScaled (2974383232661/1644638208000:ℚ) (36605398714779,36822935493700), powerIntervalFromScaled (99337739253/54821273600:ℚ) (36760522968553,36979695666226)⟩,⟨powerIntervalFromScaled (37484840910793139/25000000000000000:ℚ) (18025085294623,18040245786970), powerIntervalFromScaled (193306390260267271/125000000000000000:ℚ) (18853765722322,18870833506969)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49539337079/27410636800:ℚ) (36550896502007,36767859227635), powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701)⟩,⟨powerIntervalFromScaled (37348585378863139/25000000000000000:ℚ) (17929861840709,17944806610618), powerIntervalFromScaled (192679047966204771/125000000000000000:ℚ) (18764832684292,18781693243779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (766630511993/411159552000:ℚ) (39134592698539,39379171551731), powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471)⟩,⟨powerIntervalFromScaled (43807825870193139/25000000000000000:ℚ) (22612276045329,22638617765848), powerIntervalFromScaled (225397429813329771/125000000000000000:ℚ) (23573294715936,23602157681314)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (123/128:ℚ) (9160713733822,9164364630760), powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364)⟩ ![
    ⟨⟨powerIntervalFromScaled (99337739253/54821273600:ℚ) (36760522968553,36979695666226), powerIntervalFromScaled (373953758431/205579776000:ℚ) (37071841152097,37294306069116)⟩,⟨powerIntervalFromScaled (374104110742183271/250000000000000000:ℚ) (17973049772187,17988092292101), powerIntervalFromScaled (784348039931113441/500000000000000000:ℚ) (19249528180122,19267525378092)⟩⟩,
    ⟨⟨powerIntervalFromScaled (74457326987/41115955200:ℚ) (36710859656724,36929508282701), powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047)⟩,⟨powerIntervalFromScaled (372862527946458271/250000000000000000:ℚ) (17886352710162,17901199153517), powerIntervalFromScaled (782331094977663441/500000000000000000:ℚ) (19177570258870,19195397597265)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22591580167/12092928000:ℚ) (39300598119938,39546978830471), powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159)⟩,⟨powerIntervalFromScaled (437605989526808271/250000000000000000:ℚ) (22576827123124,22603076945466), powerIntervalFromScaled (913820806933263441/500000000000000000:ℚ) (24039886834447,24069994269720)⟩⟩])

private theorem secondRRRRRLRChecked : secondRRRRRLR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRRRRRL : SmallRowFastTree := .split secondRRRRRLL secondRRRRRLR

private theorem secondRRRRRLChecked : secondRRRRRL.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRRRRRLLChecked secondRRRRRLRChecked

private def secondRRRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (31/32:ℚ) (9325363599767,9328324751364), powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614)⟩ ![
    ⟨⟨powerIntervalFromScaled (373953758431/205579776000:ℚ) (37071841152097,37294306069116), powerIntervalFromScaled (1501563978653/822319104000:ℚ) (37384586439757,37610370815129)⟩,⟨powerIntervalFromScaled (754440173419915417/500000000000000000:ℚ) (18191207596673,18206746148244), powerIntervalFromScaled (1581735153730775177/1000000000000000000:ℚ) (19482698753017,19501248995455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6229497477/3426329600:ℚ) (37031925046017,37253967170047), powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863)⟩,⟨powerIntervalFromScaled (752444368115915417/500000000000000000:ℚ) (18121252255573,18136631337980), powerIntervalFromScaled (1578695550804175177/1000000000000000000:ℚ) (19428264819913,19446685594587)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96385019131/51394944000:ℚ) (39633754794700,39883761409159), powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813)⟩,⟨powerIntervalFromScaled (882535855550065417/500000000000000000:ℚ) (22852149740721,22879115395404), powerIntervalFromScaled (1842908307199175177/1000000000000000000:ℚ) (24332528475244,24363423056887)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (125/128:ℚ) (9491614593349,9493865941614), powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262)⟩ ![
    ⟨⟨powerIntervalFromScaled (1501563978653/822319104000:ℚ) (37384586439757,37610370815129), powerIntervalFromScaled (251218820597/137053184000:ℚ) (37698759872041,37927891020461)⟩,⟨powerIntervalFromScaled (760654196585225261/500000000000000000:ℚ) (18409554932671,18425593693511), powerIntervalFromScaled (1594739215968726619/1000000000000000000:ℚ) (19716115063277,19735222930932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75050612461/41115955200:ℚ) (37354510164466,37579974785863), powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353)⟩,⟨powerIntervalFromScaled (759150382820675261/500000000000000000:ℚ) (18356639527465,18372556723325), powerIntervalFromScaled (1592703349657926619/1000000000000000000:ℚ) (19679514971893,19698535140428)⟩⟩,
    ⟨⟨powerIntervalFromScaled (129007763403/68526592000:ℚ) (39968440177685,40222102349813), powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631)⟩,⟨powerIntervalFromScaled (889846883481625261/500000000000000000:ℚ) (23128027136773,23155714826269), powerIntervalFromScaled (1858150398885726619/1000000000000000000:ℚ) (24625799890369,24657488364409)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (63/64:ℚ) (9659469288765,9660990616262), powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464)⟩ ![
    ⟨⟨powerIntervalFromScaled (251218820597/137053184000:ℚ) (37698759872041,37927891020461), powerIntervalFromScaled (1513061868511/822319104000:ℚ) (38014362486236,38246867797899)⟩,⟨powerIntervalFromScaled (47928137983155287/31250000000000000:ℚ) (18628078149050,18644621230505), powerIntervalFromScaled (321541617513031943/200000000000000000:ℚ) (19949762983305,19969432988086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37673627599/20557977600:ℚ) (37678616156066,37907532357353), powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849)⟩,⟨powerIntervalFromScaled (11966297217683353/7812500000000000:ℚ) (18592501526600,18608962251248), powerIntervalFromScaled (321337083712031943/200000000000000000:ℚ) (19931307299643,19950932758630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194253251947/102789888000:ℚ) (40304655384565,40562002849631), powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147)⟩,⟨powerIntervalFromScaled (56071561459792787/31250000000000000:ℚ) (23404446184909,23432862048818), powerIntervalFromScaled (374673543597991943/200000000000000000:ℚ) (24919687522624,24952176570283)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (127/128:ℚ) (9828930243787,9829701174464), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (1513061868511/822319104000:ℚ) (38014362486236,38246867797899), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (773028124311687231/500000000000000000:ℚ) (18846763724932,18863815172248), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/161239040:ℚ) (38004244161151,38236641107849), powerIntervalFromScaled (296642737/160609200:ℚ) (38331395316427,38567302256835)⟩,⟨powerIntervalFromScaled (772522208057437231/500000000000000000:ℚ) (18828825361785,18845834971597), powerIntervalFromScaled (1620641591021883797/1000000000000000000:ℚ) (20183628495049,20203865080173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (389989717579/205579776000:ℚ) (40642401527559,40903464102147), powerIntervalFromScaled (2038921517/1070728000:ℚ) (40981679715449,41246487297254)⟩,⟨powerIntervalFromScaled (904430076377837231/500000000000000000:ℚ) (23681393857558,23710543972707), powerIntervalFromScaled (1888560095063783797/1000000000000000000:ℚ) (25214177912958,25247474150733)⟩⟩]))

private theorem secondRRRRRRChecked : secondRRRRRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true) true)=true :=
  by decide +kernel

private def secondRRRRR : SmallRowFastTree := .split secondRRRRRL secondRRRRRR

private theorem secondRRRRRChecked : secondRRRRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRRLChecked secondRRRRRRChecked

private def secondRRRR : SmallRowFastTree := .split secondRRRRL secondRRRRR

private theorem secondRRRRChecked : secondRRRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRRLChecked secondRRRRRChecked

private def secondRRR : SmallRowFastTree := .split secondRRRL secondRRRR

private theorem secondRRRChecked : secondRRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  SmallRowFastTree.check_split secondRRRLChecked secondRRRRChecked

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB9T7Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB9T7Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB9T7Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB9T7Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB9T7Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB9T7Pack4Fast.wy smallRowParametersB9T7Pack4Fast.wz smallRowParametersB9T7Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(927505853/1070728000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(3150337181/3212184000:ℚ),(3150337181/3212184000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5534009273129/8000000000000:ℚ)):ℝ)*|u|^p+(((3831921273129/8000000000000:ℚ)):ℝ)*|v|^p+(((2883/12500:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((319/100:ℚ)):ℝ)≤p → p≤(((16/5:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(5748944929/6424368000:ℚ),(296642737/321218400:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(2038921517/2141456000:ℚ),(296642737/321218400:ℚ),(3150337181/3212184000:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((5148299273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4665619273129/8000000000000:ℚ)):ℝ)*|v|^p+(((21413/125000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB9T6Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB9T7Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
