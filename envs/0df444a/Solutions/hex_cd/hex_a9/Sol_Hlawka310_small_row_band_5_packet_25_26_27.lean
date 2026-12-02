-- Prove2me | solution 1 for Hlawka310.small_row_band_5_packet_25_26_27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T14:10:46.285535+00:00
-- url     : https://prove2.me/submissions/b884d2d2-3e3f-4b22-b64a-85f06053c23a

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

def smallRowParametersB5T25Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)],![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)]⟩,(9064852273129/8000000000000:ℚ),(2614652273129/8000000000000:ℚ),(-45163/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619)⟩,⟨powerIntervalFromScaled (79779747442287231/500000000000000000:ℚ) (679499283206,682190021194), powerIntervalFromScaled (242022382550399853/250000000000000000:ℚ) (9535964022790,9536629976379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (85843723/377904000:ℚ) (407067509656,413145636003)⟩,⟨powerIntervalFromScaled (20353375482687231/500000000000000000:ℚ) (91833189511,92468432569), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616)⟩,⟨powerIntervalFromScaled (15215183496587231/500000000000000000:ℚ) (59960973292,60413582896), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619), powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739)⟩,⟨powerIntervalFromScaled (541383534733494543/1000000000000000000:ℚ) (4069620390738,4075001271008), powerIntervalFromScaled (518141666301713229/500000000000000000:ℚ) (10535241402060,10536049965080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (407067509656,413145636003), powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448)⟩,⟨powerIntervalFromScaled (520148835716994543/1000000000000000000:ℚ) (3837902792313,3843308421369), powerIntervalFromScaled (458338429020913229/500000000000000000:ℚ) (8803237899853,8804887244653)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/160609200:ℚ) (304303669934,309263677616), powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994)⟩,⟨powerIntervalFromScaled (517711420162394543/1000000000000000000:ℚ) (3811582295789,3816989458216), powerIntervalFromScaled (453144331101563229/500000000000000000:ℚ) (8657460570255,8659295113687)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739), powerIntervalFromScaled (20502227/535364000:ℚ) (8701778951,8990348526)⟩,⟨powerIntervalFromScaled (874477394349481199/1000000000000000000:ℚ) (8215895503147,8218268775424), powerIntervalFromScaled (50687572659651061/50000000000000000:ℚ) (10201817492203,10202117526709)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448), powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644)⟩,⟨powerIntervalFromScaled (863288658189981199/1000000000000000000:ℚ) (8062341093224,8064893637214), powerIntervalFromScaled (49606753191406061/50000000000000000:ℚ) (9884980599090,9885148671328)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/200761500:ℚ) (23759763731,24433798994), powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014)⟩,⟨powerIntervalFromScaled (845237885652981199/1000000000000000000:ℚ) (7816560221860,7819390739211), powerIntervalFromScaled (49488236362301061/50000000000000000:ℚ) (9850398952600,9850617174305)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8701778951,8990348526), powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614)⟩,⟨powerIntervalFromScaled (984962309939306601/1000000000000000000:ℚ) (9780452920752,9780772031193), powerIntervalFromScaled (268032282302895163/250000000000000000:ℚ) (11072619620918,11074280316791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1530954473/12848736000:ℚ) (101013644279,103185582644), powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187)⟩,⟨powerIntervalFromScaled (946529488382006601/1000000000000000000:ℚ) (9226431306053,9227523148210), powerIntervalFromScaled (265282182482770163/250000000000000000:ℚ) (10906809723951,10908203300739)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1606092000:ℚ) (279031375955,283693308014), powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292)⟩,⟨powerIntervalFromScaled (904219948471506601/1000000000000000000:ℚ) (8628522753019,8630393632974), powerIntervalFromScaled (260831739190870163/250000000000000000:ℚ) (10640166028085,10641137860645)⟩⟩])

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614), powerIntervalFromScaled (265308487/2141456000:ℚ) (109893167869,112212250622)⟩,⟨powerIntervalFromScaled (264805179596178061/250000000000000000:ℚ) (10878130781468,10879478531991), powerIntervalFromScaled (539836189053600999/500000000000000000:ℚ) (11186776189382,11188622922072)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187), powerIntervalFromScaled (265487967/1007744000:ℚ) (560661043335,568189802028)⟩,⟨powerIntervalFromScaled (253405740811028061/250000000000000000:ℚ) (10199925863891,10200223058678), powerIntervalFromScaled (520869397085750999/500000000000000000:ℚ) (10616479403778,10617414244569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/803046000:ℚ) (856049849557,865847065292), powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056)⟩,⟨powerIntervalFromScaled (240978141735328061/250000000000000000:ℚ) (9475743364138,9476493346399), powerIntervalFromScaled (499885826082000999/500000000000000000:ℚ) (9996654616351,9996659532322)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (265308487/2141456000:ℚ) (109893167869,112212250622), powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901)⟩,⟨powerIntervalFromScaled (533114017335942959/500000000000000000:ℚ) (10983573509935,10985090294299), powerIntervalFromScaled (135796334820171099/125000000000000000:ℚ) (11288455706030,11290469588829)⟩⟩,
    ⟨⟨powerIntervalFromScaled (265487967/1007744000:ℚ) (560661043335,568189802028), powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528)⟩,⟨powerIntervalFromScaled (506840126654592959/500000000000000000:ℚ) (10200769274197,10201067735050), powerIntervalFromScaled (130161736376846099/125000000000000000:ℚ) (10609846899134,10610771395794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2267203949/6424368000:ℚ) (1054255770904,1065293765056), powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322)⟩,⟨powerIntervalFromScaled (478014766514892959/500000000000000000:ℚ) (9362421644712,9363328224115), powerIntervalFromScaled (123991802282233599/125000000000000000:ℚ) (9882051822356,9882224148727)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901), powerIntervalFromScaled (80847089/428291200:ℚ) (272896841954,277484837780)⟩,⟨powerIntervalFromScaled (534549760547779441/500000000000000000:ℚ) (11026875134542,11028461768245), powerIntervalFromScaled (1089072610376926767/1000000000000000000:ℚ) (11329553079231,11331634905523)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528), powerIntervalFromScaled (16506313687/51394944000:ℚ) (860074646416,869899034058)⟩,⟨powerIntervalFromScaled (504929050733879441/500000000000000000:ℚ) (10144548900998,10144763193260), powerIntervalFromScaled (1037053170634026767/1000000000000000000:ℚ) (10546693191076,10547519499207)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1237797193/3212184000:ℚ) (1274776387649,1286991029322), powerIntervalFromScaled (2683984823/6424368000:ℚ) (1517928217427,1531234613933)⟩,⟨powerIntervalFromScaled (471862271740129441/500000000000000000:ℚ) (9186400303079,9187546121857), powerIntervalFromScaled (979755406441126767/1000000000000000000:ℚ) (9704794682479,9705222094138)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/428291200:ℚ) (272896841954,277484837780), powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651)⟩,⟨powerIntervalFromScaled (1067828120817570919/1000000000000000000:ℚ) (11007695940230,11009251605215), powerIntervalFromScaled (870213646433573/800000000000000:ℚ) (11309689248621,11311738207900)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16506313687/51394944000:ℚ) (860074646416,869899034058), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897)⟩,⟨powerIntervalFromScaled (1002181831292970919/1000000000000000000:ℚ) (10031935498436,10031982578970), powerIntervalFromScaled (823239422076613/800000000000000:ℚ) (10427823198876,10428466208173)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2683984823/6424368000:ℚ) (1517928217427,1531234613933), powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478)⟩,⟨powerIntervalFromScaled (927019779134870919/1000000000000000000:ℚ) (8949145287485,8950605720170), powerIntervalFromScaled (770611136395733/800000000000000:ℚ) (9466402483850,9467165449644)⟩⟩]))

private theorem firstLRRLChecked : firstLRRL.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def firstLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651), powerIntervalFromScaled (306312941/1070728000:ℚ) (669900281440,678336675156)⟩,⟨powerIntervalFromScaled (1046957623121283307/1000000000000000000:ℚ) (10694378240079,10695435028965), powerIntervalFromScaled (54321294119930293/50000000000000000:ℚ) (11289294903574,11291310171558)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897), powerIntervalFromScaled (10477977371/25697472000:ℚ) (1440243878645,1453222681221)⟩,⟨powerIntervalFromScaled (969469022514783307/1000000000000000000:ℚ) (9555879206568,9556517248592), powerIntervalFromScaled (51064415431655293/50000000000000000:ℚ) (10312968999129,10313436799220)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/321218400:ℚ) (1784006089005,1798299775478), powerIntervalFromScaled (1654578067/3212184000:ℚ) (2386028313074,2401909966946)⟩,⟨powerIntervalFromScaled (874600293942283307/1000000000000000000:ℚ) (8217587279893,8219958553445), powerIntervalFromScaled (47323131024670293/50000000000000000:ℚ) (9225476352667,9226569485427)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (669900281440,678336675156), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (254879429587772551/250000000000000000:ℚ) (10286822570201,10287250746847), powerIntervalFromScaled (530349985928112769/500000000000000000:ℚ) (10900363065198,10901746331132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10477977371/25697472000:ℚ) (1440243878645,1453222681221), powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202)⟩,⟨powerIntervalFromScaled (232902219008622551/250000000000000000:ℚ) (9014126997290,9015502168301), powerIntervalFromScaled (491832806067862769/500000000000000000:ℚ) (9761593983836,9761940170589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1654578067/3212184000:ℚ) (2386028313074,2401909966946), powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364)⟩,⟨powerIntervalFromScaled (203703207979572551/250000000000000000:ℚ) (7407802967412,7411070472255), powerIntervalFromScaled (444543584346412769/500000000000000000:ℚ) (8417779107015,8419910285617)⟩⟩])

private theorem firstLRRRChecked : firstLRRR.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split firstLRRL firstLRRR

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split firstLRRLChecked firstLRRRChecked

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031)⟩,⟨powerIntervalFromScaled (7816279014969/10000000000000:ℚ) (6969997735978,6973696485156), powerIntervalFromScaled (270192126644896939/250000000000000000:ℚ) (11203395376661,11205269336670)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902)⟩,⟨powerIntervalFromScaled (3342147959549/5000000000000:ℚ) (5542251269820,5547060747728), powerIntervalFromScaled (248308699400846939/250000000000000000:ℚ) (9901038049725,9901182775438)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/401523000:ℚ) (3082868582492,3099709261364), powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303)⟩,⟨powerIntervalFromScaled (4412374902697/10000000000000:ℚ) (3015808473883,3021126357067), powerIntervalFromScaled (219162799575971939/250000000000000000:ℚ) (8245835356594,8248173181393)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (110745259876104837/250000000000000000:ℚ) (3033284242803,3038607137499), powerIntervalFromScaled (1037414473843518801/1000000000000000000:ℚ) (10552069144043,10552903788801)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652)⟩,⟨powerIntervalFromScaled (83531630393954837/250000000000000000:ℚ) (2006661793342,2011404197241), powerIntervalFromScaled (924171547567618801/1000000000000000000:ℚ) (8908889404975,8910402309788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/803046000:ℚ) (6852523696021,6864525097303), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (696520413943518801/1000000000000000000:ℚ) (5886807383800,5891393605251)⟩⟩])

private theorem firstRLChecked : firstRL.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847)⟩,⟨powerIntervalFromScaled (39630346136886771/500000000000000000:ℚ) (243776451009,245110788231), powerIntervalFromScaled (995088172703505457/1000000000000000000:ℚ) (9928118294210,9928223560402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404)⟩,⟨powerIntervalFromScaled (3499995209036771/500000000000000000:ℚ) (6963333370,7038131455), powerIntervalFromScaled (885843998779605457/1000000000000000000:ℚ) (8372829472580,8375015174803)⟩⟩,
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (279066881505363229/500000000000000000:ℚ) (4255417282714,4260764254126)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847), powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679)⟩,⟨powerIntervalFromScaled (22080436279275147/250000000000000000:ℚ) (285671256221,287167967325), powerIntervalFromScaled (134956357178202873/200000000000000000:ℚ) (5619587592993,5624349631596)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151)⟩,⟨powerIntervalFromScaled (11915483667475147/250000000000000000:ℚ) (115709173437,116470008049), powerIntervalFromScaled (120590440158242873/200000000000000000:ℚ) (4765284975022,4770479105148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1090913437/803046000:ℚ) (19322228600814,19381514685692), powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (156696109324774853/250000000000000000:ℚ) (5043761925308,5048838135407)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (307004597928612769/500000000000000000:ℚ) (4893860231865,4899002806379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (286816543931462769/500000000000000000:ℚ) (4429666480511,4434970805743)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2390217311/1606092000:ℚ) (23508990603830,23602643789841), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (47759530191387231/500000000000000000:ℚ) (320415352503,322039768226), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩]))

private theorem firstRRChecked : firstRR.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  by decide +kernel

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T25Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T25Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288874274488662769/500000000000000000:ℚ) (4476305617678,4481596802944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84186625688149853/250000000000000000:ℚ) (2029757094724,2034519861747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (168534079980312769/500000000000000000:ℚ) (2032598301239,2037363546561)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771), powerIntervalFromScaled (1753110803/2141456000:ℚ) (6490773503703,6503774164866)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (142821149764080397/1000000000000000000:ℚ) (577660629482,580086512721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670), powerIntervalFromScaled (19124323/30232320:ℚ) (3718840257385,3735909762676)⟩,⟨powerIntervalFromScaled (146563823794194543/1000000000000000000:ℚ) (599973777369,602459805636), powerIntervalFromScaled (417174003968680397/1000000000000000000:ℚ) (2777925561970,2783160045228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (322836769/535364000:ℚ) (3353675734376,3370681599604), powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455)⟩,⟨powerIntervalFromScaled (89904754616294543/1000000000000000000:ℚ) (293204035734,294728938813), powerIntervalFromScaled (383729760851180397/1000000000000000000:ℚ) (2457813715713,2462888143853)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (1753110803/2141456000:ℚ) (6490773503703,6503774164866), powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113142472035613229/500000000000000000:ℚ) (1133693092230,1137326427586)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19124323/30232320:ℚ) (3718840257385,3735909762676), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (26577878969231787/100000000000000000:ℚ) (1435011401550,1439111823651), powerIntervalFromScaled (251739134351513229/500000000000000000:ℚ) (3659039655344,3664450385120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2169891677/3212184000:ℚ) (4285655930988,4302500454455), powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006)⟩,⟨powerIntervalFromScaled (18148983917581787/100000000000000000:ℚ) (820601795126,823622852016), powerIntervalFromScaled (223398350671363229/500000000000000000:ℚ) (3071640631143,3076974007488)⟩⟩]))

private theorem secondLLChecked : secondLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726), powerIntervalFromScaled (3788053921/4282912000:ℚ) (7670476126484,7679899778034)⟩,⟨powerIntervalFromScaled (105617238650981199/1000000000000000000:ℚ) (371242745303,373044106430), powerIntervalFromScaled (53009201083336877/250000000000000000:ℚ) (1030657000167,1034104925774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606)⟩,⟨powerIntervalFromScaled (380349387993781199/1000000000000000000:ℚ) (2426156833581,2431212224408), powerIntervalFromScaled (122214641278236877/250000000000000000:ℚ) (3504429185556,3509833988912)⟩⟩,
    ⟨⟨powerIntervalFromScaled (120138137/160609200:ℚ) (5341295730234,5356825747006), powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141)⟩,⟨powerIntervalFromScaled (280554689840281199/1000000000000000000:ℚ) (1553393564843,1557650771130), powerIntervalFromScaled (101113930629236877/250000000000000000:ℚ) (2654729523042,2659909194224)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (3788053921/4282912000:ℚ) (7670476126484,7679899778034), powerIntervalFromScaled (7670051947/8565824000:ℚ) (7877401517388,7886107461691)⟩,⟨powerIntervalFromScaled (37101195442949551/250000000000000000:ℚ) (611047290041,613562709976), powerIntervalFromScaled (39901957303827413/200000000000000000:ℚ) (942684050538,945961709794)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18498397873/25697472000:ℚ) (4916391099689,4932578284606), powerIntervalFromScaled (12581456729/17131648000:ℚ) (5133489255552,5149361000801)⟩,⟨powerIntervalFromScaled (105519856965199551/250000000000000000:ℚ) (2825913879414,2831167519289), powerIntervalFromScaled (94983657839727413/200000000000000000:ℚ) (3358992841048,3364382923574)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5038396543/6424368000:ℚ) (5916130971350,5930525266141), powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301)⟩,⟨powerIntervalFromScaled (78526189177699551/250000000000000000:ℚ) (1832971372818,1837547777238), powerIntervalFromScaled (74988860406507413/200000000000000000:ℚ) (2375810305575,2380834165241)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (7670051947/8565824000:ℚ) (7877401517388,7886107461691), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596)⟩,⟨powerIntervalFromScaled (77787678432087971/500000000000000000:ℚ) (654785902050,657414573258), powerIntervalFromScaled (10220027594016061/50000000000000000:ℚ) (976733418888,980078353863)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12581456729/17131648000:ℚ) (5133489255552,5149361000801), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854)⟩,⟨powerIntervalFromScaled (213992779669187971/500000000000000000:ℚ) (2884036798871,2889312038413), powerIntervalFromScaled (23939588903196061/50000000000000000:ℚ) (3399207683762,3404602745929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10309664149/12848736000:ℚ) (6215408562940,6229107712301), powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503)⟩,⟨powerIntervalFromScaled (155772292036737971/500000000000000000:ℚ) (1811124095522,1815677950858), powerIntervalFromScaled (18529992366256061/50000000000000000:ℚ) (2335586969137,2340584511609)⟩⟩]))

private theorem secondLRLLChecked : secondLRLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) false)=true :=
  by decide +kernel

private def secondLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596), powerIntervalFromScaled (7857940157/8565824000:ℚ) (8300141032299,8307303476166)⟩,⟨powerIntervalFromScaled (160074307384106601/1000000000000000000:ℚ) (682713780660,685412493367), powerIntervalFromScaled (206636844485419341/1000000000000000000:ℚ) (992429678051,995805033753)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854), powerIntervalFromScaled (39239519069/51394944000:ℚ) (5582838721500,5597924660529)⟩,⟨powerIntervalFromScaled (431012188947806601/1000000000000000000:ℚ) (2913967425667,2919253114043), powerIntervalFromScaled (479802316345919341/1000000000000000000:ℚ) (3409724127814,3415120376499)⟩⟩,
    ⟨⟨powerIntervalFromScaled (878544601/1070728000:ℚ) (6522631649479,6535547973503), powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974)⟩,⟨powerIntervalFromScaled (305817412703306601/1000000000000000000:ℚ) (1762553495908,1767055824225), powerIntervalFromScaled (363102469031519341/1000000000000000000:ℚ) (2266687353645,2271637439550)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (7857940157/8565824000:ℚ) (8300141032299,8307303476166), powerIntervalFromScaled (15809824419/17131648000:ℚ) (8407681924018,8414435664713)⟩,⟨powerIntervalFromScaled (172716195352231053/1000000000000000000:ℚ) (763140064802,766031304129), powerIntervalFromScaled (49022427294228721/250000000000000000:ℚ) (919102638474,922332647124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39239519069/51394944000:ℚ) (5582838721500,5597924660529), powerIntervalFromScaled (79226612579/102789888000:ℚ) (5698344488873,5713200870271)⟩,⟨powerIntervalFromScaled (442839674796431053/1000000000000000000:ℚ) (3031866136356,3037188629912), powerIntervalFromScaled (116954985064203721/250000000000000000:ℚ) (3285692945027,3291072124450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (431016251/513949440:ℚ) (6837828679464,6849872422974), powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233)⟩,⟨powerIntervalFromScaled (313159829300231053/1000000000000000000:ℚ) (1824898137637,1829466254355), powerIntervalFromScaled (85580236115103721/250000000000000000:ℚ) (2079174309733,2083979354963)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (15809824419/17131648000:ℚ) (8407681924018,8414435664713), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108)⟩,⟨powerIntervalFromScaled (86367600210155499/500000000000000000:ℚ) (763263098430,766154622357), powerIntervalFromScaled (7819865507847221/40000000000000000:ℚ) (915032749119,918254444273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (79226612579/102789888000:ℚ) (5698344488873,5713200870271), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599)⟩,⟨powerIntervalFromScaled (220995982735605499/500000000000000000:ℚ) (3023366719947,3028686788824), powerIntervalFromScaled (18657215248427221/40000000000000000:ℚ) (3271404101253,3276780876960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7261227871/8565824000:ℚ) (6998426169792,7009999325233), powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261)⟩,⟨powerIntervalFromScaled (153877375302505499/500000000000000000:ℚ) (1778936600260,1783456526327), powerIntervalFromScaled (13456888524751221/40000000000000000:ℚ) (2026893913457,2031654177094)⟩⟩]))

private theorem secondLRLRLChecked : secondLRLRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) false)=true :=
  by decide +kernel

private def secondLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108), powerIntervalFromScaled (15997712629/17131648000:ℚ) (8624995898392,8630904470463)⟩,⟨powerIntervalFromScaled (21513095231582743/125000000000000000:ℚ) (759185173099,762067248384), powerIntervalFromScaled (97128256071655563/500000000000000000:ℚ) (906541077067,909745340442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599), powerIntervalFromScaled (80721761461/102789888000:ℚ) (5933171648058,5947528206588)⟩,⟨powerIntervalFromScaled (55055298530020243/125000000000000000:ℚ) (3007849735796,3013165287371), powerIntervalFromScaled (232170513592305563/500000000000000000:ℚ) (3249956512488,3255329507883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5504138669/6424368000:ℚ) (7161027578273,7172106943261), powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898)⟩,⟨powerIntervalFromScaled (37696920626145243/125000000000000000:ℚ) (1726849156020,1731312353770), powerIntervalFromScaled (164875209369855563/500000000000000000:ℚ) (1968273843557,1972981533458)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/64:ℚ) (725703193546,734570186553), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (15997712629/17131648000:ℚ) (8624995898392,8630904470463), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8734770388422,8740242390619)⟩,⟨powerIntervalFromScaled (170829015570704743/1000000000000000000:ℚ) (750954394275,753817300192), powerIntervalFromScaled (96186972166237381/500000000000000000:ℚ) (893698475053,896876152102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80721761461/102789888000:ℚ) (5933171648058,5947528206588), powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279)⟩,⟨powerIntervalFromScaled (438194968104704743/1000000000000000000:ℚ) (2985389865077,2990698669527), powerIntervalFromScaled (230778184682937381/500000000000000000:ℚ) (3221441231265,3226808878168)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22249425739/25697472000:ℚ) (7325636317227,7336198438898), powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683)⟩,⟨powerIntervalFromScaled (294625560064304743/1000000000000000000:ℚ) (1668858265993,1673255582887), powerIntervalFromScaled (161154951224487381/500000000000000000:ℚ) (1903547497654,1908194150282)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968)⟩ ![
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8734770388422,8740242390619), powerIntervalFromScaled (952094167/1007744000:ℚ) (8845290812817,8850316852183)⟩,⟨powerIntervalFromScaled (1351298243690287/8000000000000000:ℚ) (738641812516,741475794045), powerIntervalFromScaled (189853758407886483/1000000000000000000:ℚ) (876597487986,879739340517)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40734667951/51394944000:ℚ) (6052496848327,6066582865279), powerIntervalFromScaled (27405636781/34263296000:ℚ) (6173098976684,6186900515923)⟩,⟨powerIntervalFromScaled (3482031312698287/8000000000000000:ℚ) (2956078938948,2961378564230), powerIntervalFromScaled (458081112417386483/1000000000000000000:ℚ) (3185966237849,3191326712538)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3747049467/4282912000:ℚ) (7492255768786,7502276945683), powerIntervalFromScaled (267237269/302323200:ℚ) (7660889285476,7670345569400)⟩,⟨powerIntervalFromScaled (2295275269916687/8000000000000000:ℚ) (1605214466854,1609536063505), powerIntervalFromScaled (314105220371486483/1000000000000000000:ℚ) (1832975337001,1837551745477)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/64:ℚ) (570717154093,578333349968), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (952094167/1007744000:ℚ) (8845290812817,8850316852183), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559)⟩,⟨powerIntervalFromScaled (10397442287597413/62500000000000000:ℚ) (722341469100,725136692318), powerIntervalFromScaled (46675253269320163/250000000000000000:ℚ) (855352497497,858449158804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (27405636781/34263296000:ℚ) (6173098976684,6186900515923), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (26976477339803663/62500000000000000:ℚ) (2920025998469,2925313746746), powerIntervalFromScaled (113480049172645163/250000000000000000:ℚ) (3143656539844,3149007700679)⟩⟩,
    ⟨⟨powerIntervalFromScaled (267237269/302323200:ℚ) (7660889285476,7670345569400), powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607)⟩,⟨powerIntervalFromScaled (17401949224797413/62500000000000000:ℚ) (1536197755419,1540433036907), powerIntervalFromScaled (76285291452845163/250000000000000000:ℚ) (1756846152668,1761342297983)⟩⟩]))

private theorem secondLRLRRChecked : secondLRLRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true) true)=true :=
  by decide +kernel

private def secondLRLR : SmallRowFastTree := .split secondLRLRL secondLRLRR

private theorem secondLRLRChecked : secondLRLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRLRLChecked secondLRLRRChecked

private def secondLRL : SmallRowFastTree := .split secondLRLL secondLRLR

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  SmallRowFastTree.check_split secondLRLLChecked secondLRLRChecked

private def secondLRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9068572241601,9072677969985)⟩,⟨powerIntervalFromScaled (40793536612103061/250000000000000000:ℚ) (702170654139,704917164372), powerIntervalFromScaled (182921027669575769/1000000000000000000:ℚ) (830100047095,833141980075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (3348482369/4111595520:ℚ) (6418141473855,6431331706485)⟩,⟨powerIntervalFromScaled (106827193199603061/250000000000000000:ℚ) (2877357425795,2882630271394), powerIntervalFromScaled (449078824261175769/1000000000000000000:ℚ) (3094654343095,3099993669844)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1434252433/1606092000:ℚ) (7831540190780,7840407388607), powerIntervalFromScaled (7726969997/8565824000:ℚ) (8004211779680,8012465455151)⟩,⟨powerIntervalFromScaled (67298849482953061/250000000000000000:ℚ) (1462119294854,1466256846008), powerIntervalFromScaled (295422795256175769/1000000000000000000:ℚ) (1675478611659,1679883597656)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9068572241601,9072677969985), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566)⟩,⟨powerIntervalFromScaled (159362479684948959/1000000000000000000:ℚ) (678270392035,680958075402), powerIntervalFromScaled (89259706479800999/500000000000000000:ℚ) (800999363525,803976822366)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3348482369/4111595520:ℚ) (6418141473855,6431331706485), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005)⟩,⟨powerIntervalFromScaled (422314203041048959/1000000000000000000:ℚ) (2828217151178,2833471680206), powerIntervalFromScaled (221781244867100999/500000000000000000:ℚ) (3039119300163,3044443835170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7726969997/8565824000:ℚ) (8004211779680,8012465455151), powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666)⟩,⟨powerIntervalFromScaled (259206790574948959/1000000000000000000:ℚ) (1383323511399,1387351036968), powerIntervalFromScaled (142477729575850999/500000000000000000:ℚ) (1589223139858,1593525132781)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152)⟩,⟨powerIntervalFromScaled (71776333473392959/500000000000000000:ℚ) (582000666137,584438345931), powerIntervalFromScaled (22403316593208599/125000000000000000:ℚ) (805652131512,808640001960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475)⟩,⟨powerIntervalFromScaled (201989628207242959/500000000000000000:ℚ) (2650148796401,2655326269802), powerIntervalFromScaled (55387680225108599/125000000000000000:ℚ) (3034492229870,3039815465500)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11706890527/12848736000:ℚ) (8178907319190,8186522794666), powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983)⟩,⟨powerIntervalFromScaled (115331954631842959/500000000000000000:ℚ) (1165980030373,1169668565567), powerIntervalFromScaled (34933657928658599/125000000000000000:ℚ) (1544596348920,1548842373877)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744)⟩,⟨powerIntervalFromScaled (54712177349579441/500000000000000000:ℚ) (391012166189,392879494036), powerIntervalFromScaled (139316900977413/800000000000000:ℚ) (772414606796,775327218392)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072)⟩,⟨powerIntervalFromScaled (182080230533179441/500000000000000000:ℚ) (2276370376231,2281327315500), powerIntervalFromScaled (348419120722773/800000000000000:ℚ) (2958765833552,2964066318002)⟩⟩,
    ⟨⟨powerIntervalFromScaled (397992053/428291200:ℚ) (8534383181327,8540647266983), powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369)⟩,⟨powerIntervalFromScaled (84773111618329441/500000000000000000:ℚ) (742706933285,745550497676), powerIntervalFromScaled (209294739283733/800000000000000:ℚ) (1402220730898,1406275231766)⟩⟩])

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (70162236694712769/500000000000000000:ℚ) (562925978416,565311451029)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (272074580149683307/1000000000000000000:ℚ) (1485087828382,1489256259562), powerIntervalFromScaled (198030826686912769/500000000000000000:ℚ) (2574398208559,2579537634158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3101375929/3212184000:ℚ) (9269763074522,9273017816369), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (30898609964583307/1000000000000000000:ℚ) (61317573723,61778392094), powerIntervalFromScaled (100356846274012769/500000000000000000:ℚ) (951029985896,954324300383)⟩⟩]

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (163841698259/1000000000000:ℚ) (706383359545,709140113282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (396027004859/10000000000000:ℚ) (88207147649,88822567013), powerIntervalFromScaled (85722955166596939/250000000000000000:ℚ) (2084256370034,2089065664470)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1549598376117/5000000000000:ℚ) (1797301120759,1801840509104)⟩⟩]

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613)⟩,⟨powerIntervalFromScaled (8727266454357743/125000000000000000:ℚ) (202431933846,203595570842), powerIntervalFromScaled (40588310080070163/250000000000000000:ℚ) (697001159943,699735049264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763)⟩,⟨powerIntervalFromScaled (7310582141179837/250000000000000000:ℚ) (56562570740,56994415072), powerIntervalFromScaled (16565334531129757/125000000000000000:ℚ) (517670098812,519927833175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1899994559/1606092000:ℚ) (14351958422744,14376096752234), powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862)⟩,⟨powerIntervalFromScaled (26876381396670243/125000000000000000:ℚ) (1051907194375,1055394552902), powerIntervalFromScaled (87575268911295163/250000000000000000:ℚ) (2150570988991,2155434075732)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523)⟩,⟨powerIntervalFromScaled (103429557334231053/1000000000000000000:ℚ) (360030969072,361794233850), powerIntervalFromScaled (6213424166011221/40000000000000000:ℚ) (653308024598,655932941124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11881676515509,11891208465079)⟩,⟨powerIntervalFromScaled (1199772935764779/40000000000000000:ℚ) (58706359341,59151336922), powerIntervalFromScaled (87082451475468947/1000000000000000000:ℚ) (279817668200,281292269876)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7832849299/6424368000:ℚ) (15314122813592,15344509812862), powerIntervalFromScaled (15898569661/12848736000:ℚ) (15807745807904,15841449609828)⟩,⟨powerIntervalFromScaled (290192043182731053/1000000000000000000:ℚ) (1632194009175,1636548149789), powerIntervalFromScaled (14601191643231221/40000000000000000:ℚ) (2284336514490,2289299046531)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582)⟩,⟨powerIntervalFromScaled (107853076399106601/1000000000000000000:ℚ) (382813465735,384653619382), powerIntervalFromScaled (162692599137619341/1000000000000000000:ℚ) (699136734579,701875844561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11881676515509,11891208465079), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626)⟩,⟨powerIntervalFromScaled (16143278557980659/1000000000000000000:ℚ) (23686425526,23897820095), powerIntervalFromScaled (76407693448393399/1000000000000000000:ℚ) (231028718200,232311616856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15898569661/12848736000:ℚ) (15807745807904,15841449609828), powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848)⟩,⟨powerIntervalFromScaled (316199235791106601/1000000000000000000:ℚ) (1850906375230,1855501004230), powerIntervalFromScaled (394676145064219341/1000000000000000000:ℚ) (2561214412467,2566346883957)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14146665674200,14169509174476)⟩,⟨powerIntervalFromScaled (30844674071780433/250000000000000000:ℚ) (466188106317,468293399465), powerIntervalFromScaled (7685581053336061/50000000000000000:ℚ) (643325476730,645924902109)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626), powerIntervalFromScaled (7574335791/6852659200:ℚ) (12402055053746,12414479311901)⟩,⟨powerIntervalFromScaled (1089568259538939/50000000000000000:ℚ) (36761521701,37065655003), powerIntervalFromScaled (13601355037519567/250000000000000000:ℚ) (140465205380,141348537928)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1344286727/1070728000:ℚ) (16309754132956,16346905110848), powerIntervalFromScaled (32495752511/25697472000:ℚ) (16563908525256,16602832458554)⟩,⟨powerIntervalFromScaled (88460755882055433/250000000000000000:ℚ) (2182504359330,2187392270639), powerIntervalFromScaled (19852197473726061/50000000000000000:ℚ) (2583758249590,2588902552072)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14146665674200,14169509174476), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590)⟩,⟨powerIntervalFromScaled (62192974421887971/500000000000000000:ℚ) (471774789625,473897014974), powerIntervalFromScaled (77768991237814879/500000000000000000:ℚ) (654555450072,657183536120)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7574335791/6852659200:ℚ) (12402055053746,12414479311901), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148)⟩,⟨powerIntervalFromScaled (8287377684285121/500000000000000000:ℚ) (24619713819,24838026929), powerIntervalFromScaled (25037556600812029/500000000000000000:ℚ) (124392711599,125197327966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (32495752511/25697472000:ℚ) (16563908525256,16602832458554), powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956)⟩,⟨powerIntervalFromScaled (183055116974687971/500000000000000000:ℚ) (2294249497379,2299218931970), powerIntervalFromScaled (205177706456114879/500000000000000000:ℚ) (2711656426598,2716862447278)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070)⟩,⟨powerIntervalFromScaled (12487469900898957/100000000000000000:ℚ) (474493223751,476623652824), powerIntervalFromScaled (31369644774907413/200000000000000000:ℚ) (662649802248,665298370020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12755609873494,12770057760276)⟩,⟨powerIntervalFromScaled (2363364960972587/200000000000000000:ℚ) (14996487139,15140494318), powerIntervalFromScaled (4620671937611043/100000000000000000:ℚ) (110570113711,111304588450)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16364311787/12848736000:ℚ) (16820166098999,16860896151956), powerIntervalFromScaled (10987164879/8565824000:ℚ) (17078529108117,17121098633250)⟩,⟨powerIntervalFromScaled (37799308946108957/100000000000000000:ℚ) (2404167517838,2409209328025), powerIntervalFromScaled (84657452498507413/200000000000000000:ℚ) (2837769740074,2843027927361)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823)⟩,⟨powerIntervalFromScaled (31210405823024551/250000000000000000:ℚ) (474309099850,476438973998), powerIntervalFromScaled (78819332891623193/500000000000000000:ℚ) (667548207951,670209099640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12755609873494,12770057760276), powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453)⟩,⟨powerIntervalFromScaled (3760584876876807/500000000000000000:ℚ) (7735905466,7817793289), powerIntervalFromScaled (10700871177425449/250000000000000000:ℚ) (98845702191,99518689630)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10987164879/8565824000:ℚ) (17078529108117,17121098633250), powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076)⟩,⟨powerIntervalFromScaled (97372109688149551/250000000000000000:ℚ) (2512042192378,2517147842416), powerIntervalFromScaled (217918002054273193/500000000000000000:ℚ) (2961872833787,2967174307265)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (57/128:ℚ) (1742272788976,1756424575205)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14648109448610,14674139838038)⟩,⟨powerIntervalFromScaled (26366001042441471/200000000000000000:ℚ) (513710663161,515956951367), powerIntervalFromScaled (37654819836036877/250000000000000000:ℚ) (624452534921,627003140282)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453), powerIntervalFromScaled (232463094817/205579776000:ℚ) (13024267207076,13040283521892)⟩,⟨powerIntervalFromScaled (3191588067613123/250000000000000000:ℚ) (16794522958,16952974520), powerIntervalFromScaled (6464409748598529/200000000000000000:ℚ) (65500187979,65986040075)⟩⟩,
    ⟨⟨powerIntervalFromScaled (331943657/256974720:ℚ) (17338999792955,17383442330076), powerIntervalFromScaled (22207200821/17131648000:ℚ) (17470026210203,17515417889018)⟩,⟨powerIntervalFromScaled (81627947274841471/200000000000000000:ℚ) (2690232121415,2695428433757), powerIntervalFromScaled (108686771110536877/250000000000000000:ℚ) (2951037090382,2956335093778)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1742272788976,1756424575205), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14648109448610,14674139838038), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528)⟩,⟨powerIntervalFromScaled (32876049861224781/250000000000000000:ℚ) (511851637511,514092536045), powerIntervalFromScaled (9408505732047841/62500000000000000:ℚ) (623947299339,626496586330)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232463094817/205579776000:ℚ) (13024267207076,13040283521892), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194)⟩,⟨powerIntervalFromScaled (691307751289659/62500000000000000:ℚ) (13612156957,13744827183), powerIntervalFromScaled (7720006177125219/250000000000000000:ℚ) (61263544851,61724037149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22207200821/17131648000:ℚ) (17470026210203,17515417889018), powerIntervalFromScaled (33427236763/25697472000:ℚ) (17601580380442,17647929655710)⟩,⟨powerIntervalFromScaled (103423968901049781/250000000000000000:ℚ) (2744058546318,2749278777657), powerIntervalFromScaled (27539287839435341/62500000000000000:ℚ) (3009713116477,3015029216725)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (59/128:ℚ) (1877010969518,1891604725558)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14793096118892,14820063059409)⟩,⟨powerIntervalFromScaled (65523178647024949/500000000000000000:ℚ) (509242840152,511476158491), powerIntervalFromScaled (75160385678995321/500000000000000000:ℚ) (622640165890,625186039228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194), powerIntervalFromScaled (77986081233/68526592000:ℚ) (13205037004317,13222123282993)⟩,⟨powerIntervalFromScaled (4736603141804679/500000000000000000:ℚ) (10847578600,10956959273), powerIntervalFromScaled (14777911259375051/500000000000000000:ℚ) (57453201744,57890516582)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33427236763/25697472000:ℚ) (17601580380442,17647929655710), powerIntervalFromScaled (67087344589/51394944000:ℚ) (17733662579968,17780977929596)⟩,⟨powerIntervalFromScaled (209576832373874949/500000000000000000:ℚ) (2797260591990,2802502939105), powerIntervalFromScaled (223206129188345321/500000000000000000:ℚ) (3067769146569,3073101497050)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1877010969518,1891604725558), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14793096118892,14820063059409), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659)⟩,⟨powerIntervalFromScaled (130456097302939571/1000000000000000000:ℚ) (505885774031,508109308985), powerIntervalFromScaled (74986451572162329/500000000000000000:ℚ) (620530221105,623070575667)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77986081233/68526592000:ℚ) (13205037004317,13222123282993), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455)⟩,⟨powerIntervalFromScaled (4001801988037671/500000000000000000:ℚ) (8473631766,8562182417), powerIntervalFromScaled (28349814154560429/1000000000000000000:ℚ) (54051298387,54467605006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67087344589/51394944000:ℚ) (17733662579968,17780977929596), powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248)⟩,⟨powerIntervalFromScaled (424512743410539571/1000000000000000000:ℚ) (2849814905201,2855077637931), powerIntervalFromScaled (226048825451612329/500000000000000000:ℚ) (3125180872959,3130527704723)⟩⟩]))

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  by decide +kernel

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (61/128:ℚ) (2017153319145,2032159119600)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14938846873995,14966762006122)⟩,⟨powerIntervalFromScaled (324332608883569/2500000000000000:ℚ) (501783071220,503994605195), powerIntervalFromScaled (149492077995141439/1000000000000000000:ℚ) (617617591285,620150310189)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455), powerIntervalFromScaled (235453392581/205579776000:ℚ) (13387140224460,13405316066285)⟩,⟨powerIntervalFromScaled (6652515988558561/1000000000000000000:ℚ) (6462807820,6532945594), powerIntervalFromScaled (68155915222681/2500000000000000:ℚ) (51040942201,51438394984)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5610017971/4282912000:ℚ) (17866273084266,17914563009248), powerIntervalFromScaled (13510617343/10278988800:ℚ) (17999412168004,18048685192366)⟩,⟨powerIntervalFromScaled (1074431891671069/2500000000000000:ℚ) (2901698702826,2906980163100), powerIntervalFromScaled (457684396619541439/1000000000000000000:ℚ) (3181924548947,3187284169775)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2017153319145,2032159119600), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14938846873995,14966762006122), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504)⟩,⟨powerIntervalFromScaled (32219206373833377/250000000000000000:ℚ) (496938515003,499135814276), powerIntervalFromScaled (29775578540747499/200000000000000000:ℚ) (613903457615,616426410290)⟩⟩,
    ⟨⟨powerIntervalFromScaled (235453392581/205579776000:ℚ) (13387140224460,13405316066285), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723)⟩,⟨powerIntervalFromScaled (1084067074872501/200000000000000000:ℚ) (4787235991,4841324523), powerIntervalFromScaled (6573459864541623/250000000000000000:ℚ) (48406355085,48787092420)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13510617343/10278988800:ℚ) (17999412168004,18048685192366), powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788)⟩,⟨powerIntervalFromScaled (108733338724058377/250000000000000000:ℚ) (2952889757208,2958188358050), powerIntervalFromScaled (92634422986427499/200000000000000000:ℚ) (3237976974800,3243347768230)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (63/128:ℚ) (2162728744282,2178114702596)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15085362236755,15114237244378)⟩,⟨powerIntervalFromScaled (31971769446237919/250000000000000000:ℚ) (491357065275,493537878290), powerIntervalFromScaled (74064974877546523/500000000000000000:ℚ) (609390073712,611901113959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723), powerIntervalFromScaled (236948541463/205579776000:ℚ) (13570578142274,13589863251552)⟩,⟨powerIntervalFromScaled (2153724763753477/500000000000000000:ℚ) (3418672498,3459009624), powerIntervalFromScaled (6361147555412081/250000000000000000:ℚ) (46133027316,46499171143)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33892978889/25697472000:ℚ) (18133080105046,18183344775788), powerIntervalFromScaled (22672942947/17131648000:ℚ) (18267277168456,18318542055493)⟩,⟨powerIntervalFromScaled (109998548401887919/250000000000000000:ℚ) (3003366382479,3008680606975), powerIntervalFromScaled (234280215433296523/500000000000000000:ℚ) (3293315484593,3298695908918)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2162728744282,2178114702596), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15085362236755,15114237244378), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (126763440129881199/1000000000000000000:ℚ) (485044887490,487206943179), powerIntervalFromScaled (73623928577081571/500000000000000000:ℚ) (604080785729,606577749791)⟩⟩,
    ⟨⟨powerIntervalFromScaled (236948541463/205579776000:ℚ) (13570578142274,13589863251552), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (1657120177018429/500000000000000000:ℚ) (2328489231,2357293351), powerIntervalFromScaled (24714969318218801/1000000000000000000:ℚ) (44207875623,44561531741)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22672942947/17131648000:ℚ) (18267277168456,18318542055493), powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606)⟩,⟨powerIntervalFromScaled (444954933299981199/1000000000000000000:ℚ) (3053107421724,3058435821965), powerIntervalFromScaled (236924487448331571/500000000000000000:ℚ) (3347917933850,3353306521086)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (65/128:ℚ) (2313765365656,2329497678814)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (41671668073/34263296000:ℚ) (15232642727989,15262489338218)⟩,⟨powerIntervalFromScaled (62752778570912017/500000000000000000:ℚ) (478009385467,480150391621), powerIntervalFromScaled (73115614131663229/500000000000000000:ℚ) (597980055205,600460759837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (15896246023/13705318400:ℚ) (13755352025665,13775766211236)⟩,⟨powerIntervalFromScaled (1220542217436771/500000000000000000:ℚ) (1487664619,1507059487), powerIntervalFromScaled (12052661406387983/500000000000000000:ℚ) (42619401632,42962660766)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1066432811/803046000:ℚ) (18402003630500,18454277326606), powerIntervalFromScaled (68484570967/51394944000:ℚ) (18537259762652,18590550883408)⟩,⟨powerIntervalFromScaled (224907619653912017/500000000000000000:ℚ) (3102092234947,3107433430941), powerIntervalFromScaled (239518691391163229/500000000000000000:ℚ) (3401762687953,3407158042781)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (65/128:ℚ) (2313765365656,2329497678814), powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253)⟩ ![
    ⟨⟨powerIntervalFromScaled (41671668073/34263296000:ℚ) (15232642727989,15262489338218), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15306570058992,15336906881658)⟩,⟨powerIntervalFromScaled (124113078195085443/1000000000000000000:ℚ) (470259238418,472376880100), powerIntervalFromScaled (18134960205767317/125000000000000000:ℚ) (591093484839,593555725395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (15896246023/13705318400:ℚ) (13755352025665,13775766211236), powerIntervalFromScaled (119595632393/102789888000:ℚ) (13848240348816,13869226533387)⟩,⟨powerIntervalFromScaled (211044147620183/125000000000000000:ℚ) (866784919,878782694), powerIntervalFromScaled (23615992037314557/1000000000000000000:ℚ) (41357845996,41692785661)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68484570967/51394944000:ℚ) (18537259762652,18590550883408), powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334)⟩,⟨powerIntervalFromScaled (454574781661385443/1000000000000000000:ℚ) (3150300687777,3155653366343), powerIntervalFromScaled (60515661926717317/125000000000000000:ℚ) (3454828611237,3460229409911)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253), powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500)⟩ ![
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15306570058992,15336906881658), powerIntervalFromScaled (41859556283/34263296000:ℚ) (15380688866515,15411518849540)⟩,⟨powerIntervalFromScaled (245171314583579/2000000000000000:ℚ) (461804442617,463896380646), powerIntervalFromScaled (143792840919302243/1000000000000000000:ℚ) (583427847437,585869395982)⟩⟩,
    ⟨⟨powerIntervalFromScaled (119595632393/102789888000:ℚ) (13848240348816,13869226533387), powerIntervalFromScaled (239938839227/205579776000:ℚ) (13941463135757,13963026310525)⟩,⟨powerIntervalFromScaled (1056412982197757/1000000000000000000:ℚ) (436084195,442566948), powerIntervalFromScaled (46494627451621/2000000000000000:ℚ) (40415332947,40744020040)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2290581401/1713164800:ℚ) (18673045835602,18727363019334), powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983)⟩,⟨powerIntervalFromScaled (918466469905579/2000000000000000:ℚ) (3197713140879,3203076054505), powerIntervalFromScaled (489112358663602243/1000000000000000000:ℚ) (3507095056747,3512500045990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (67/128:ℚ) (2470290563613,2486333554500), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (41859556283/34263296000:ℚ) (15380688866515,15411518849540), powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769)⟩,⟨powerIntervalFromScaled (120922952932420279/1000000000000000000:ℚ) (452656358223,454720227737), powerIntervalFromScaled (142370334608825603/1000000000000000000:ℚ) (574991118289,577409721744)⟩⟩,
    ⟨⟨powerIntervalFromScaled (239938839227/205579776000:ℚ) (13941463135757,13963026310525), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178)⟩,⟨powerIntervalFromScaled (545625350274397/1000000000000000000:ℚ) (165642229,168343973), powerIntervalFromScaled (22999620143379721/1000000000000000000:ℚ) (39785999626,40110493700)⟩⟩,
    ⟨⟨powerIntervalFromScaled (68950313093/51394944000:ℚ) (18809362119257,18864714026983), powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124)⟩,⟨powerIntervalFromScaled (463790278206620279/1000000000000000000:ℚ) (3244310439987,3249682405676), powerIntervalFromScaled (493998223244325603/1000000000000000000:ℚ) (3558541856600,3563949852467)⟩⟩]))

private theorem secondRRLLLLChecked : secondRRLLLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) false)=true :=
  by decide +kernel

private def secondRRLLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769), powerIntervalFromScaled (42047444493/34263296000:ℚ) (15529501169162,15561326338119)⟩,⟨powerIntervalFromScaled (119124627992365337/1000000000000000000:ℚ) (442827761841,444861170964), powerIntervalFromScaled (35202949003721557/250000000000000000:ℚ) (565792511327,568185889646)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178), powerIntervalFromScaled (241433988109/205579776000:ℚ) (14128912726968,14151644907433)⟩,⟨powerIntervalFromScaled (39086763428443/250000000000000000:ℚ) (26539873,27045450), powerIntervalFromScaled (22873239209334663/1000000000000000000:ℚ) (39466104675,39788461774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017399767/755808000:ℚ) (18946208882749,19002604198124), powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698)⟩,⟨powerIntervalFromScaled (468245594757465337/1000000000000000000:ℚ) (3290073906568,3295453804656), powerIntervalFromScaled (124695636143196557/250000000000000000:ℚ) (3609149312923,3614559199645)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (69/128:ℚ) (2632331019539,2648647177127), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (42047444493/34263296000:ℚ) (15529501169162,15561326338119), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15604194793004,15636521998232)⟩,⟨powerIntervalFromScaled (117190349603418881/1000000000000000000:ℚ) (432332905551,434333434171), powerIntervalFromScaled (139116863080806509/1000000000000000000:ℚ) (555842519407,558208363819)⟩⟩,
    ⟨⟨powerIntervalFromScaled (241433988109/205579776000:ℚ) (14128912726968,14151644907433), powerIntervalFromScaled (4843631251/4111595520:ℚ) (14223139843186,14246464064933)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22868494615981119/1000000000000000000:ℚ) (39454111153,39776388058)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23138685073/17131648000:ℚ) (19083586394438,19141033823698), powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824)⟩,⟨powerIntervalFromScaled (472598872131018881/1000000000000000000:ℚ) (3334985329025,3340372101981), powerIntervalFromScaled (503464982640006509/1000000000000000000:ℚ) (3658898189328,3664308918133)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337)⟩ ![
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15604194793004,15636521998232), powerIntervalFromScaled (42235332703/34263296000:ℚ) (15679080150797,15711912361622)⟩,⟨powerIntervalFromScaled (115119789039497847/1000000000000000000:ℚ) (421187583216,423152781915), powerIntervalFromScaled (34321294566900853/250000000000000000:ℚ) (545152959177,547488930485)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4843631251/4111595520:ℚ) (14223139843186,14246464064933), powerIntervalFromScaled (80976378997/68526592000:ℚ) (14317702047093,14341623352886)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (22985705942302153/1000000000000000000:ℚ) (39750739906,40074998624)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34824463141/25697472000:ℚ) (19221494921917,19280003193824), powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806)⟩,⟨powerIntervalFromScaled (476849801930797847/1000000000000000000:ℚ) (3379026954439,3384419605645), powerIntervalFromScaled (127011300471500853/250000000000000000:ℚ) (3707769702872,3713180290792)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (71/128:ℚ) (2799912753794,2816462771337), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (42235332703/34263296000:ℚ) (15679080150797,15711912361622), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670)⟩,⟨powerIntervalFromScaled (56456310804079061/500000000000000000:ℚ) (409409205109,411336594258), powerIntervalFromScaled (67658194217202207/500000000000000000:ℚ) (533737021046,536040748006)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80976378997/68526592000:ℚ) (14317702047093,14341623352886), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11612594381120939/500000000000000000:ℚ) (40358990995,40687303296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13976359469/10278988800:ℚ) (19359934732016,19419512597806), powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136)⟩,⟨powerIntervalFromScaled (240499039865029061/500000000000000000:ℚ) (3422181480822,3427579073333), powerIntervalFromScaled (256261435540502207/500000000000000000:ℚ) (3755745516518,3761155045165)⟩⟩]))

private theorem secondRRLLLRChecked : secondRRLLLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false) true)=true :=
  by decide +kernel

private def secondRRLLL : SmallRowFastTree := .split secondRRLLLL secondRRLLLR

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLLChecked secondRRLLLRChecked

private def secondRRLLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (73/128:ℚ) (2973061160566,2989803971961)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670), powerIntervalFromScaled (42423220913/34263296000:ℚ) (15829426324329,15863277475630)⟩,⟨powerIntervalFromScaled (110568526545329991/1000000000000000000:ℚ) (397016882030,398903951092), powerIntervalFromScaled (133210144722895433/1000000000000000000:ℚ) (521609324840,523878402641)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062), powerIntervalFromScaled (14377899169/12092928000:ℚ) (14507832337373,14532962990799)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (23587254750070009/1000000000000000000:ℚ) (41284132563,41618584373)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2921444517/2141456000:ℚ) (19498906090811,19559562324136), powerIntervalFromScaled (70347539471/51394944000:ℚ) (19638409263623,19700152660499)⟩,⟨powerIntervalFromScaled (485043404967029991/1000000000000000000:ℚ) (3464432049812,3469833705100), powerIntervalFromScaled (516897663209795433/1000000000000000000:ℚ) (3802807732011,3808215346346)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (73/128:ℚ) (2973061160566,2989803971961), powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815)⟩ ![
    ⟨⟨powerIntervalFromScaled (42423220913/34263296000:ℚ) (15829426324329,15863277475630), powerIntervalFromScaled (21258582509/17131648000:ℚ) (15904887267812,15939252364624)⟩,⟨powerIntervalFromScaled (21617437383055853/200000000000000000:ℚ) (384031520394,385875727468), powerIntervalFromScaled (65483051223266373/500000000000000000:ℚ) (508785981891,511017970746)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14377899169/12092928000:ℚ) (14507832337373,14532962990799), powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005)⟩,⟨powerIntervalFromScaled (22383257683627/500000000000000000:ℚ) (4247572,4340161), powerIntervalFromScaled (4814442356064147/200000000000000000:ℚ) (42533658286,42876353745)⟩⟩,
    ⟨⟨powerIntervalFromScaled (70347539471/51394944000:ℚ) (19638409263623,19700152660499), powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779)⟩,⟨powerIntervalFromScaled (97797096168935853/200000000000000000:ℚ) (3505762239827,3511167136507), powerIntervalFromScaled (260584627681016373/500000000000000000:ℚ) (3848938883190,3854343790269)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (37/64:ℚ) (3061730638561,3078553906815), powerIntervalFromScaled (75/128:ℚ) (3151801039967,3168693854408)⟩ ![
    ⟨⟨powerIntervalFromScaled (21258582509/17131648000:ℚ) (15904887267812,15939252364624), powerIntervalFromScaled (42611109123/34263296000:ℚ) (15980540200735,16015422233647)⟩,⟨powerIntervalFromScaled (13183536189183031/125000000000000000:ℚ) (370475930023,372274701680), powerIntervalFromScaled (128583920984814591/1000000000000000000:ℚ) (495284664374,497477088251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40861976719/34263296000:ℚ) (14603400732436,14629143675005), powerIntervalFromScaled (49183886951/41115955200:ℚ) (14699304832572,14725665158159)⟩,⟨powerIntervalFromScaled (391786563985409/1000000000000000000:ℚ) (101958024,103694964), powerIntervalFromScaled (3085045503016969/125000000000000000:ℚ) (44117216246,44470281275)⟩⟩,
    ⟨⟨powerIntervalFromScaled (35290205267/25697472000:ℚ) (19778444515024,19841283893779), powerIntervalFromScaled (23604427199/17131648000:ℚ) (19919012108845,19982956310064)⟩,⟨powerIntervalFromScaled (61603001779333031/125000000000000000:ℚ) (3546156059630,3551563432170), powerIntervalFromScaled (525337328626514591/1000000000000000000:ℚ) (3894121929694,3899523397396)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (75/128:ℚ) (3151801039967,3168693854408), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (42611109123/34263296000:ℚ) (15980540200735,16015422233647), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568)⟩,⟨powerIntervalFromScaled (51355762386712349/500000000000000000:ℚ) (356374946816,358125678281), powerIntervalFromScaled (126063263680761377/1000000000000000000:ℚ) (481124682904,483275028424)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49183886951/41115955200:ℚ) (14699304832572,14725665158159), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313)⟩,⟨powerIntervalFromScaled (862690844738623/1000000000000000000:ℚ) (324094420,329055861), powerIntervalFromScaled (12706006021437651/500000000000000000:ℚ) (46046513389,46412098622)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23604427199/17131648000:ℚ) (19919012108845,19982956310064), powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649)⟩,⟨powerIntervalFromScaled (248279357792212349/500000000000000000:ℚ) (3585597942283,3591007079694), powerIntervalFromScaled (529401567988861377/1000000000000000000:ℚ) (3938340251032,3943737606770)⟩⟩]))

private theorem secondRRLLRLChecked : secondRRLLRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) false)=true :=
  by decide +kernel

private def secondRRLLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568), powerIntervalFromScaled (21446470719/17131648000:ℚ) (16208651571271,16245102408934)⟩,⟨powerIntervalFromScaled (89179462431196311/1000000000000000000:ℚ) (289744995277,291256988544), powerIntervalFromScaled (131079319923319423/1000000000000000000:ℚ) (509430520725,511664385051)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313), powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (36904577123003689/1000000000000000000:ℚ) (79543724667,80110870773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3552307633/2569747200:ℚ) (20060112308176,20125170194649), powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973)⟩,⟨powerIntervalFromScaled (489552174581796311/1000000000000000000:ℚ) (3511716447952,3517121752382), powerIntervalFromScaled (547691429627219423/1000000000000000000:ℚ) (4139279539130,4144649137025)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (39/64:ℚ) (3430447738199,3447481632681), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (21446470719/17131648000:ℚ) (16208651571271,16245102408934), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120)⟩,⟨powerIntervalFromScaled (8265757100351787/100000000000000000:ℚ) (259234720729,260630118373), powerIntervalFromScaled (125381707523036969/1000000000000000000:ℚ) (477318445140,479457375874)⟩⟩,
    ⟨⟨powerIntervalFromScaled (124081079039/102789888000:ℚ) (14989032894904,15017276059722), powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (3930429663318213/100000000000000000:ℚ) (87235088296,87845156304)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11918649131/8565824000:ℚ) (20343911572070,20411223505973), powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460)⟩,⟨powerIntervalFromScaled (49618357108341787/100000000000000000:ℚ) (3581629817330,3587038806151), powerIntervalFromScaled (555406448457036969/1000000000000000000:ℚ) (4224986232480,4230339588160)⟩⟩])

private theorem secondRRLLRRChecked : secondRRLLRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true) true)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split secondRRLLRL secondRRLLRR

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  SmallRowFastTree.check_split secondRRLLRLChecked secondRRLLRRChecked

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120), powerIntervalFromScaled (21634358929/17131648000:ℚ) (16515491760641,16554076526512)⟩,⟨powerIntervalFromScaled (18894550756635821/250000000000000000:ℚ) (227363394187,228631313151), powerIntervalFromScaled (119124986939980397/1000000000000000000:ℚ) (442829716796,444863132009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230), powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (10550965872539179/250000000000000000:ℚ) (96823581766,97485763091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4498602307/3212184000:ℚ) (20629844396824,20699446094460), powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454)⟩,⟨powerIntervalFromScaled (125598487481735821/250000000000000000:ℚ) (3647499868058,3652910492216), powerIntervalFromScaled (562701355734180397/1000000000000000000:ℚ) (4306536933802,4311872461987)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/64:ℚ) (3821768589492,3838825295564), powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479)⟩ ![
    ⟨⟨powerIntervalFromScaled (21634358929/17131648000:ℚ) (16515491760641,16554076526512), powerIntervalFromScaled (10864151517/8565824000:ℚ) (16670066572192,16709736477496)⟩,⟨powerIntervalFromScaled (67939054720116649/1000000000000000000:ℚ) (194499848498,195629382133), powerIntervalFromScaled (28076656420294163/250000000000000000:ℚ) (406193960657,408110942397)⟩⟩,
    ⟨⟨powerIntervalFromScaled (125576227921/102789888000:ℚ) (15380046107040,15410871806171), powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (45605510639983351/1000000000000000000:ℚ) (108468703641,109192298839)⟩⟩,
    ⟨⟨powerIntervalFromScaled (36221689519/25697472000:ℚ) (20917912861023,20989840214454), powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077)⟩,⟨powerIntervalFromScaled (508181164758316649/1000000000000000000:ℚ) (3709223587180,3714634156344), powerIntervalFromScaled (142393447184819163/250000000000000000:ℚ) (4383816012380,4389132552091)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (21/32:ℚ) (4025962482731,4042956143479), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (10864151517/8565824000:ℚ) (16670066572192,16709736477496), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894)⟩,⟨powerIntervalFromScaled (8859477867730457/250000000000000000:ℚ) (74955262191,75496284967), powerIntervalFromScaled (120646724374307861/1000000000000000000:ℚ) (451142205503,453201403091)⟩⟩,
    ⟨⟨powerIntervalFromScaled (63161901181/51394944000:ℚ) (15577573634572,15609721719288), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (18452845572769543/250000000000000000:ℚ) (219618579132,220854557515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6075760097/4282912000:ℚ) (21208119031845,21282408108077), powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464)⟩,⟨powerIntervalFromScaled (122310789359055457/250000000000000000:ℚ) (3508469230567,3513874314466), powerIntervalFromScaled (605713649231307861/1000000000000000000:ℚ) (4797294333090,4802476099430)⟩⟩])

private theorem secondRRLRLChecked : secondRRLRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) false)=true :=
  by decide +kernel

private def secondRRLRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894), powerIntervalFromScaled (11052039727/8565824000:ℚ) (17296075590364,17340208196049)⟩,⟨powerIntervalFromScaled (8025724792152347/500000000000000000:ℚ) (23489281270,23699207499), powerIntervalFromScaled (5216827090836021/50000000000000000:ℚ) (364665977553,366445053098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507), powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42216855075847653/500000000000000000:ℚ) (267436654385,268863892135)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9230075677/6424368000:ℚ) (21794952705891,21874074124464), powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612)⟩,⟨powerIntervalFromScaled (248696953483102347/500000000000000000:ℚ) (3594437262572,3599846707788), powerIntervalFromScaled (30888095318651021/50000000000000000:ℚ) (4937744617363,4942868452644)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/32:ℚ) (4900136438659,4916345481674), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (11052039727/8565824000:ℚ) (17296075590364,17340208196049), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85741586221863229/1000000000000000000:ℚ) (273527830010,274978473036)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21552350021/17131648000:ℚ) (16381184494520,16418831901735), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (97106750486205457/1000000000000000000:ℚ) (328248417264,329900833530)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18693022417/12848736000:ℚ) (22390361733463,22474461841612), powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954)⟩,⟨powerIntervalFromScaled (503810973408094543/1000000000000000000:ℚ) (3662582761388,3667993512852), powerIntervalFromScaled (628085391044263229/1000000000000000000:ℚ) (5059107382382,5064176426121)⟩⟩])

private theorem secondRRLRRChecked : secondRRLRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true) true)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split secondRRLRL secondRRLRR

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRRLRLChecked secondRRLRRChecked

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24366774148074853/250000000000000000:ℚ) (330034573836,331693336163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85100826076701/500000000000000:ℚ) (746917272095,749770727122)⟩⟩,
    ⟨⟨powerIntervalFromScaled (157715779/107072800:ℚ) (22994362255048,23083588770954), powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510)⟩,⟨powerIntervalFromScaled (225061939118999/500000000000000:ℚ) (3105211215209,3110553187241), powerIntervalFromScaled (174833249691499853/250000000000000000:ℚ) (5921667678394,5926229632162)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29625803566182873/200000000000000000:ℚ) (609384456711,611895482102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42246605763662873/200000000000000000:ℚ) (1024937916031,1028375119390)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9695817803/6424368000:ℚ) (24228201495938,24328129404510), powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381)⟩,⟨powerIntervalFromScaled (89772771279357127/200000000000000000:ℚ) (3092484207587,3097822984001), powerIntervalFromScaled (356483862300319913/500000000000000000:ℚ) (6091584527654,6096023912735)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (181928061983312769/500000000000000000:ℚ) (2273583660311,2278538633442)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (203433635083362769/500000000000000000:ℚ) (2677952526217,2683143161132)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4964344433/3212184000:ℚ) (25496596220362,25607832543381), powerIntervalFromScaled (649651937/401523000:ℚ) (28137542682309,28273258889250)⟩,⟨powerIntervalFromScaled (147139811017987231/500000000000000000:ℚ) (1665988141050,1670382121151), powerIntervalFromScaled (854498872757472417/1000000000000000000:ℚ) (7942356893562,7945046532680)⟩⟩])

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T25Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T25Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T25Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T25Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T25Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T25Pack4Fast.wy smallRowParametersB5T25Pack4Fast.wz smallRowParametersB5T25Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T26Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)]⟩,(9184524273129/8000000000000:ℚ),(4780164273129/8000000000000:ℚ),(-340357/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619)⟩,⟨powerIntervalFromScaled (79779747442287231/500000000000000000:ℚ) (679499283206,682190021194), powerIntervalFromScaled (242022382550399853/250000000000000000:ℚ) (9535964022790,9536629976379)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (273875517/1070728000:ℚ) (526026894617,533247967457)⟩,⟨powerIntervalFromScaled (26301344730737231/500000000000000000:ℚ) (133698928171,134549472620), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (85843723/377904000:ℚ) (407067509656,413145636003)⟩,⟨powerIntervalFromScaled (20353375482687231/500000000000000000:ℚ) (91833189511,92468432569), powerIntervalFromScaled (177126246893024853/250000000000000000:ℚ) (6035801711360,6040282112224)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619), powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739)⟩,⟨powerIntervalFromScaled (541383534733494543/1000000000000000000:ℚ) (4069620390738,4075001271008), powerIntervalFromScaled (518141666301713229/500000000000000000:ℚ) (10535241402060,10536049965080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (526026894617,533247967457), powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318)⟩,⟨powerIntervalFromScaled (521949178682594543/1000000000000000000:ℚ) (3857380726833,3862785050251), powerIntervalFromScaled (464343545593613229/500000000000000000:ℚ) (8972737197284,8974166755139)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85843723/377904000:ℚ) (407067509656,413145636003), powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448)⟩,⟨powerIntervalFromScaled (520148835716994543/1000000000000000000:ℚ) (3837902792313,3843308421369), powerIntervalFromScaled (458338429020913229/500000000000000000:ℚ) (8803237899853,8804887244653)⟩⟩])

private theorem firstLLChecked : firstLL.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739), powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614)⟩,⟨powerIntervalFromScaled (867764871392981199/1000000000000000000:ℚ) (8123662326106,8126143789168), powerIntervalFromScaled (273210210983220163/250000000000000000:ℚ) (11386948147135,11389125228430)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318), powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070)⟩,⟨powerIntervalFromScaled (856991519947381199/1000000000000000000:ℚ) (7976324518381,7978975614053), powerIntervalFromScaled (268269444322695163/250000000000000000:ℚ) (11086955709560,11088639673534)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3978399/1070728000:ℚ) (56397910,59643448), powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187)⟩,⟨powerIntervalFromScaled (829332049835681199/1000000000000000000:ℚ) (7601997594764,7605061513608), powerIntervalFromScaled (267806113641995163/250000000000000000:ℚ) (11058953533825,11060592074514)⟩⟩]) (.split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614), powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901)⟩,⟨powerIntervalFromScaled (262985335539203061/250000000000000000:ℚ) (10768935715840,10770110005560), powerIntervalFromScaled (136456967041971099/125000000000000000:ℚ) (11368887534209,11371034595342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070), powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679)⟩,⟨powerIntervalFromScaled (259816891344753061/250000000000000000:ℚ) (10579655542789,10580533029954), powerIntervalFromScaled (135132244706221099/125000000000000000:ℚ) (11207785254098,11209666412141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1507084079/6424368000:ℚ) (436378429482,442751666187), powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528)⟩,⟨powerIntervalFromScaled (249848390198528061/250000000000000000:ℚ) (9991116213684,9991129264605), powerIntervalFromScaled (131715269050008599/125000000000000000:ℚ) (10795616730392,10796833253927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901), powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651)⟩,⟨powerIntervalFromScaled (528913184504229441/500000000000000000:ℚ) (10857187710843,10858502066704), powerIntervalFromScaled (877517045926613/800000000000000:ℚ) (11448820539401,11451100784098)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679), powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263)⟩,⟨powerIntervalFromScaled (523077981973629441/500000000000000000:ℚ) (10682400564640,10683438548291), powerIntervalFromScaled (867504962368453/800000000000000:ℚ) (11258225281643,11260189327300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7511550001/25697472000:ℚ) (701798745720,710483826528), powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897)⟩,⟨powerIntervalFromScaled (496090039741929441/500000000000000000:ℚ) (9885637719989,9885804837566), powerIntervalFromScaled (835901494132293/800000000000000:ℚ) (10663298248351,10664306281886)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (1009525250933283307/1000000000000000000:ℚ) (10139657628734,10139864619859), powerIntervalFromScaled (544626326502462769/500000000000000000:ℚ) (11332293272759,11334379637052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (1009525250933283307/1000000000000000000:ℚ) (10139657628734,10139864619859), powerIntervalFromScaled (538848094680662769/500000000000000000:ℚ) (11156833513837,11158631283160)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1499127281/4282912000:ℚ) (1035749207608,1046679253897), powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202)⟩,⟨powerIntervalFromScaled (921616408616683307/1000000000000000000:ℚ) (8872825053876,8874384740594), powerIntervalFromScaled (512057539619712769/500000000000000000:ℚ) (10354755622457,10355286950606)⟩⟩]))

private theorem firstLRChecked : firstLR.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  by decide +kernel

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (257351689/535364000:ℚ) (2055209860112,2070319612323)⟩,⟨powerIntervalFromScaled (9206580387677/10000000000000:ℚ) (8859310183102,8860887345645), powerIntervalFromScaled (1036419159389616693/1000000000000000000:ℚ) (10537261618546,10538073310659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175)⟩,⟨powerIntervalFromScaled (378504325793/400000000000:ℚ) (9222594511847,9223691538488), powerIntervalFromScaled (1036419159389616693/1000000000000000000:ℚ) (10537261618546,10538073310659)⟩⟩,
    ⟨⟨powerIntervalFromScaled (747574441/1606092000:ℚ) (1917032589497,1931748820202), powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507)⟩,⟨powerIntervalFromScaled (8166506998493/10000000000000:ℚ) (7432296172270,7435538407304), powerIntervalFromScaled (948885450413416693/1000000000000000000:ℚ) (9260097280698,9261143531260)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2055209860112,2070319612323), powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031)⟩,⟨powerIntervalFromScaled (635408927407627/800000000000000:ℚ) (7135668064542,7139208242340), powerIntervalFromScaled (244854267635471939/250000000000000000:ℚ) (9699884993546,9700319403358)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480)⟩,⟨powerIntervalFromScaled (688238403771707/800000000000000:ℚ) (8021453355886,8024052915022), powerIntervalFromScaled (251235884744521939/250000000000000000:ℚ) (10072404832165,10072511789352)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7463809213/12848736000:ℚ) (3093543785327,3110393001507), powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902)⟩,⟨powerIntervalFromScaled (544850279737947/800000000000000:ℚ) (5696391612422,5701104991004), powerIntervalFromScaled (218895919505096939/250000000000000000:ℚ) (8231128054099,8233483311679)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031), powerIntervalFromScaled (396278647/535364000:ℚ) (5221547774579,5237279369472)⟩,⟨powerIntervalFromScaled (165105492173454837/250000000000000000:ℚ) (5445246735493,5450113473706), powerIntervalFromScaled (920217035297193399/1000000000000000000:ℚ) (8853093377706,8854678568924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834)⟩,⟨powerIntervalFromScaled (195600464339404837/250000000000000000:ℚ) (6980111687055,6983800920003), powerIntervalFromScaled (986203041921393399/1000000000000000000:ℚ) (9798508715279,9798801852493)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1491170483/2141456000:ℚ) (4576012359780,4592604080902), powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373)⟩,⟨powerIntervalFromScaled (136367750875929837/250000000000000000:ℚ) (4114716207065,4120089981499), powerIntervalFromScaled (806974109021293399/1000000000000000000:ℚ) (7303625314587,7306998967048)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5221547774579,5237279369472), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (26103521512213939/50000000000000000:ℚ) (3858693673797,3864097903998), powerIntervalFromScaled (859618006087718801/1000000000000000000:ℚ) (8012165736139,8014775932144)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619)⟩,⟨powerIntervalFromScaled (35802476040948939/50000000000000000:ℚ) (6130200984853,6134611536317), powerIntervalFromScaled (981725155126318801/1000000000000000000:ℚ) (9733393924890,9733780499477)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10430236583/12848736000:ℚ) (6373484113397,6386789021373), powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652)⟩,⟨powerIntervalFromScaled (20660795615783939/50000000000000000:ℚ) (2739395442560,2744613663605), powerIntervalFromScaled (744424372205918801/1000000000000000000:ℚ) (6489365715790,6493491267466)⟩⟩]))

private theorem firstRLChecked : firstRL.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  by decide +kernel

private def firstRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (107041121/107072800:ℚ) (9993610431584,9993640003513)⟩,⟨powerIntervalFromScaled (190326852603586771/500000000000000000:ℚ) (2429001396550,2434058522717), powerIntervalFromScaled (79807055888888213/100000000000000000:ℚ) (7185865746856,7189356756974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178)⟩,⟨powerIntervalFromScaled (331574442370336771/500000000000000000:ℚ) (5478219581617,5483067138978), powerIntervalFromScaled (99255023435858213/100000000000000000:ℚ) (9891041621563,9891200885950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2978362567/3212184000:ℚ) (8493812011586,8500233840652), powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608)⟩,⟨powerIntervalFromScaled (142811080248836771/500000000000000000:ℚ) (1594673779431,1598982480760), powerIntervalFromScaled (68882638496498213/100000000000000000:ℚ) (5791779169150,5796429998599)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993610431584,9993640003513), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11440173037269,11447334485899)⟩,⟨powerIntervalFromScaled (391549217121319603/1000000000000000000:ℚ) (2531539259709,2536655712428), powerIntervalFromScaled (158051925647469543/250000000000000000:ℚ) (5107829899501,5112875737510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267)⟩,⟨powerIntervalFromScaled (725339071484519603/1000000000000000000:ℚ) (6247071179550,6251392300404), powerIntervalFromScaled (228952230145219543/250000000000000000:ℚ) (8791028592047,8792693584589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4465554651/4282912000:ℚ) (10939386178687,10943955450608), powerIntervalFromScaled (28276541591/25697472000:ℚ) (12282935264237,12294688273157)⟩,⟨powerIntervalFromScaled (306813838395519603/1000000000000000000:ℚ) (1770973763062,1775485163781), powerIntervalFromScaled (134407531969894543/250000000000000000:ℚ) (4028349396019,4033736136085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11440173037269,11447334485899), powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847)⟩,⟨powerIntervalFromScaled (16446363225173979/50000000000000000:ℚ) (1961079334416,1965780396455), powerIntervalFromScaled (591207896211305457/1000000000000000000:ℚ) (4629913626467,4635156525944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495)⟩,⟨powerIntervalFromScaled (35921849236933979/50000000000000000:ℚ) (6160170311641,6164558239677), powerIntervalFromScaled (925071633319405457/1000000000000000000:ℚ) (8921604666379,8923101026086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28276541591/25697472000:ℚ) (12282935264237,12294688273157), powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404)⟩,⟨powerIntervalFromScaled (12833328132388979/50000000000000000:ℚ) (1363506894830,1367505724447), powerIntervalFromScaled (506931673514505457/1000000000000000000:ℚ) (3695869283480,3701279993386)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14649292761250,14675330767264)⟩,⟨powerIntervalFromScaled (66486716239650147/250000000000000000:ℚ) (1436341166228,1440443427140), powerIntervalFromScaled (275068919980401/500000000000000:ℚ) (4166396483702,4171761222158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329)⟩,⟨powerIntervalFromScaled (178891361338025147/250000000000000000:ℚ) (6124130148452,6128545256531), powerIntervalFromScaled (469229443157701/500000000000000:ℚ) (9111400465410,9112646721662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7439938819/6424368000:ℚ) (13710040924058,13730177151404), powerIntervalFromScaled (10414322987/8565824000:ℚ) (15221346628349,15251118481841)⟩,⟨powerIntervalFromScaled (52092023375225147/250000000000000000:ℚ) (1004635519490,1008034278212), powerIntervalFromScaled (239154127430501/500000000000000:ℚ) (3394179415935,3399573893896)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14649292761250,14675330767264), powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679)⟩,⟨powerIntervalFromScaled (101328666584780087/500000000000000000:ℚ) (964553218820,967874291840), powerIntervalFromScaled (101805403414402873/200000000000000000:ℚ) (3718272556399,3723682990018)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560)⟩,⟨powerIntervalFromScaled (358213128840730087/500000000000000000:ℚ) (6134926998769,6139333996894), powerIntervalFromScaled (191225093880602873/200000000000000000:ℚ) (9363798164354,9364702853599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10414322987/8565824000:ℚ) (15221346628349,15251118481841), powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151)⟩,⟨powerIntervalFromScaled (80998761361180087/500000000000000000:ℚ) (694764867724,697493279835), powerIntervalFromScaled (90364326072422873/200000000000000000:ℚ) (3122385789824,3127731952706)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679), powerIntervalFromScaled (283545721/214145600:ℚ) (18285842543846,18337246169454)⟩,⟨powerIntervalFromScaled (139102399222127583/1000000000000000000:ℚ) (555757851709,558123460706), powerIntervalFromScaled (467904332336907347/1000000000000000000:ℚ) (3286561385890,3291940708457)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560), powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283)⟩,⟨powerIntervalFromScaled (721498801339227583/1000000000000000000:ℚ) (6198672480960,6203031030136), powerIntervalFromScaled (978532280820407347/1000000000000000000:ℚ) (9687049285991,9687501974274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16363091323/12848736000:ℚ) (16817469121373,16858180070151), powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998)⟩,⟨powerIntervalFromScaled (117626657767727583/1000000000000000000:ℚ) (434693207088,436701162976), powerIntervalFromScaled (427528224342607347/1000000000000000000:ℚ) (2879522708470,2884796332619)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18285842543846,18337246169454), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (213397872807812769/500000000000000000:ℚ) (2872297511359,2877568528268)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (502674987924062769/500000000000000000:ℚ) (10078365001432,10078480797296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34209396331/25697472000:ℚ) (18499000726176,18552003583998), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (202739963691312769/500000000000000000:ℚ) (2664584685608,2669769045812)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T26Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T26Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (288874274488662769/500000000000000000:ℚ) (4476305617678,4481596802944)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2703580684971,2720002139018)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84186625688149853/250000000000000000:ℚ) (2029757094724,2034519861747)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (84186625688149853/250000000000000000:ℚ) (2029757094724,2034519861747)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771), powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (149543054958413229/500000000000000000:ℚ) (1706005958530,1710445812237)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2703580684971,2720002139018), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (145383350958194543/1000000000000000000:ℚ) (592907052865,595374167320), powerIntervalFromScaled (302502112972213229/500000000000000000:ℚ) (4789064553458,4794249528645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3690131417/6424368000:ℚ) (3019233303201,3036019516670), powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841)⟩,⟨powerIntervalFromScaled (68761175877694543/1000000000000000000:ℚ) (197957852759,199102311390), powerIntervalFromScaled (286719482060713229/500000000000000000:ℚ) (4427470374002,4432775300231)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596)⟩,⟨powerIntervalFromScaled (64083191894781199/1000000000000000000:ℚ) (178542416061,179601874259), powerIntervalFromScaled (13279610620606061/50000000000000000:ℚ) (1433535712115,1437634091496)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774)⟩,⟨powerIntervalFromScaled (440809125076981199/1000000000000000000:ℚ) (3011519834400,3016836465017), powerIntervalFromScaled (30953806225826061/50000000000000000:ℚ) (4953142527508,4958259651615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (739617643/1070728000:ℚ) (4497267304274,4513936241841), powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854)⟩,⟨powerIntervalFromScaled (336493394368981199/1000000000000000000:ℚ) (2027522268968,2032283082509), powerIntervalFromScaled (27120698659586061/50000000000000000:ℚ) (4080974031216,4086353191319)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108)⟩,⟨powerIntervalFromScaled (138574410489906601/1000000000000000000:ℚ) (552669946599,555026956805), powerIntervalFromScaled (9101441624159221/40000000000000000:ℚ) (1142888272665,1146537464910)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728)⟩,⟨powerIntervalFromScaled (527312913527906601/1000000000000000000:ℚ) (3915596202823,3920995765227), powerIntervalFromScaled (24205973071139221/40000000000000000:ℚ) (4790747454219,4795931774920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9622986157/12848736000:ℚ) (5355633176335,5371138220854), powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599)⟩,⟨powerIntervalFromScaled (407831175540806601/1000000000000000000:ℚ) (2687252799761,2692447742211), powerIntervalFromScaled (20028060498579221/40000000000000000:ℚ) (3629511364732,3634921717171)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559)⟩,⟨powerIntervalFromScaled (17385294880382743/125000000000000000:ℚ) (555640548437,558005831247), powerIntervalFromScaled (54908357483820163/250000000000000000:ℚ) (1085204718803,1088752599371)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (67485297267032743/125000000000000000:ℚ) (4053098236555,4058481536874), powerIntervalFromScaled (152348277889070163/250000000000000000:ℚ) (4840050413969,4845215176419)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1332903117/1713164800:ℚ) (5815121493824,5829734794599), powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206)⟩,⟨powerIntervalFromScaled (50543364984795243/125000000000000000:ℚ) (2653683277442,2658862447671), powerIntervalFromScaled (122429486244145163/250000000000000000:ℚ) (3513458791212,3518864212152)⟩⟩]))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566)⟩,⟨powerIntervalFromScaled (37986338272578061/250000000000000000:ℚ) (632523873177,635095458668), powerIntervalFromScaled (94860425227550999/500000000000000000:ℚ) (875698542479,878838498317)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121)⟩,⟨powerIntervalFromScaled (139698534208703061/250000000000000000:ℚ) (4262796074584,4268141449710), powerIntervalFromScaled (295839861016350999/500000000000000000:ℚ) (4635328234795,4640569294118)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5185280299/6424368000:ℚ) (6294979900730,6308482890206), powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005)⟩,⟨powerIntervalFromScaled (103724269111603061/250000000000000000:ℚ) (2755739892956,2760965109091), powerIntervalFromScaled (227939323523350999/500000000000000000:ℚ) (3163548402612,3168904045928)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152)⟩,⟨powerIntervalFromScaled (71776333473392959/500000000000000000:ℚ) (582000666137,584438345931), powerIntervalFromScaled (22403316593208599/125000000000000000:ℚ) (805652131512,808640001960)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779)⟩,⟨powerIntervalFromScaled (278231020442042959/500000000000000000:ℚ) (4236756181683,4242107106160), powerIntervalFromScaled (73413053258796099/125000000000000000:ℚ) (4585195101440,4590452841782)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14076605611/17131648000:ℚ) (6542585535474,6555448670005), powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475)⟩,⟨powerIntervalFromScaled (201989628207242959/500000000000000000:ℚ) (2650148796401,2655326269802), powerIntervalFromScaled (55387680225108599/125000000000000000:ℚ) (3034492229870,3039815465500)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9639877910227,9641514893752)⟩,⟨powerIntervalFromScaled (66348257749179441/500000000000000000:ℚ) (518665310001,520925914344), powerIntervalFromScaled (166322429190426767/1000000000000000000:ℚ) (722108343916,724903008917)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125)⟩,⟨powerIntervalFromScaled (275839087530529441/500000000000000000:ℚ) (4183498957671,4188860497841), powerIntervalFromScaled (580532104727626767/1000000000000000000:ℚ) (4507938502553,4513220368852)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21488695637/25697472000:ℚ) (6795328413339,6807493795475), powerIntervalFromScaled (8744993143/10278988800:ℚ) (7053222978671,7064631654407)⟩,⟨powerIntervalFromScaled (195192419716429441/500000000000000000:ℚ) (2520517177008,2525627549995), powerIntervalFromScaled (427700203872126767/1000000000000000000:ℚ) (2881219956021,2886494188759)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9639877910227,9641514893752), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744)⟩,⟨powerIntervalFromScaled (119426106508270919/1000000000000000000:ℚ) (444470684656,446509207654), powerIntervalFromScaled (120855160971733/800000000000000:ℚ) (627185838990,629743566246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690)⟩,⟨powerIntervalFromScaled (544491620113670919/1000000000000000000:ℚ) (4103896597007,4109272142832), powerIntervalFromScaled (457138424548213/800000000000000:ℚ) (4404684729574,4409995796827)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8744993143/10278988800:ℚ) (7053222978671,7064631654407), powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072)⟩,⟨powerIntervalFromScaled (374162212875470919/1000000000000000000:ℚ) (2368553214697,2373572400762), powerIntervalFromScaled (327787555496213/800000000000000:ℚ) (2705646581402,2710849903946)⟩⟩]))

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10348598646025,10350248104439)⟩,⟨powerIntervalFromScaled (79766480192983307/1000000000000000000:ℚ) (246058987513,247402429670), powerIntervalFromScaled (6874885139155293/50000000000000000:ℚ) (546389852174,548729295800)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201)⟩,⟨powerIntervalFromScaled (517198859716783307/1000000000000000000:ℚ) (3806054719881,3811462170454), powerIntervalFromScaled (28200433622260293/50000000000000000:ℚ) (4321203809447,4326535889349)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3706045013/4282912000:ℚ) (7316283466264,7326875438072), powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829)⟩,⟨powerIntervalFromScaled (328118030753983307/1000000000000000000:ℚ) (1954014650897,1958709166892), powerIntervalFromScaled (19661744138375293/50000000000000000:ℚ) (2547522914743,2552648058686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10348598646025,10350248104439), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (10222769345597551/250000000000000000:ℚ) (92443076870,93081633185), powerIntervalFromScaled (46415067698862769/500000000000000000:ℚ) (307287097458,308863947106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (265763436112312769/500000000000000000:ℚ) (3961526270560,3966921178068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (22983844519/25697472000:ℚ) (7857958138618,7866732598829), powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872)⟩,⟨powerIntervalFromScaled (70516761891872551/250000000000000000:ℚ) (1565677405475,1569950102049), powerIntervalFromScaled (170947093069212769/500000000000000000:ℚ) (2075377790854,2080179649822)⟩⟩])

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  by decide +kernel

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11843383304850,11852706572140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28790328607/500000000000:ℚ) (152637446062,153578565631)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261)⟩,⟨powerIntervalFromScaled (4174901733739/10000000000000:ℚ) (2781010680333,2786246431588), powerIntervalFromScaled (507956820795416693/1000000000000000000:ℚ) (3706824719261,3712235318922)⟩⟩,
    ⟨⟨powerIntervalFromScaled (296642737/321218400:ℚ) (8420462358867,8427167104872), powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944)⟩,⟨powerIntervalFromScaled (208342283757/1250000000000:ℚ) (724344674211,727144689534), powerIntervalFromScaled (298542473476416693/1000000000000000000:ℚ) (1701464647220,1705899365177)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11843383304850,11852706572140), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (120966752397093/800000000000000:ℚ) (628034486211,630594421127)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (279401577857707/800000000000000:ℚ) (2141141244523,2145996867785), powerIntervalFromScaled (118966933515346939/250000000000000000:ℚ) (3368835984664,3374227351116)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12613283921/12848736000:ℚ) (9608384504233,9610161729944), powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141)⟩,⟨powerIntervalFromScaled (41788766598827/800000000000000:ℚ) (132335493417,133179370503), powerIntervalFromScaled (56024901532446939/250000000000000000:ℚ) (1117688214393,1121293687265)⟩⟩])

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613)⟩,⟨powerIntervalFromScaled (8727266454357743/125000000000000000:ℚ) (202431933846,203595570842), powerIntervalFromScaled (40588310080070163/250000000000000000:ℚ) (697001159943,699735049264)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017)⟩,⟨powerIntervalFromScaled (87722406834829837/250000000000000000:ℚ) (2155866874983,2160734126639), powerIntervalFromScaled (53746920849217257/125000000000000000:ℚ) (2903703148455,2908985304713)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2226809727/2141456000:ℚ) (10876621148520,10880872995141), powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763)⟩,⟨powerIntervalFromScaled (7310582141179837/250000000000000000:ℚ) (56562570740,56994415072), powerIntervalFromScaled (16565334531129757/125000000000000000:ℚ) (517670098812,519927833175)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523)⟩,⟨powerIntervalFromScaled (103429557334231053/1000000000000000000:ℚ) (360030969072,361794233850), powerIntervalFromScaled (6213424166011221/40000000000000000:ℚ) (653308024598,655932941124)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8541714159238,8547949646562)⟩,⟨powerIntervalFromScaled (14572808209832779/40000000000000000:ℚ) (2277833535391,2282791504968), powerIntervalFromScaled (408666610591668947/1000000000000000000:ℚ) (2695321798700,2700520440054)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5493858233/5139494400:ℚ) (11541377867010,11549075770763), powerIntervalFromScaled (18562052257/17131648000:ℚ) (11881676515509,11891208465079)⟩,⟨powerIntervalFromScaled (1199772935764779/40000000000000000:ℚ) (58706359341,59151336922), powerIntervalFromScaled (87082451475468947/1000000000000000000:ℚ) (279817668200,281292269876)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582)⟩,⟨powerIntervalFromScaled (107853076399106601/1000000000000000000:ℚ) (382813465735,384653619382), powerIntervalFromScaled (162692599137619341/1000000000000000000:ℚ) (699136734579,701875844561)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8541714159238,8547949646562), powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315)⟩,⟨powerIntervalFromScaled (363390555689080659/1000000000000000000:ℚ) (2269322700431,2274274657573), powerIntervalFromScaled (410403929075493399/1000000000000000000:ℚ) (2712126153009,2717332383748)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18562052257/17131648000:ℚ) (11881676515509,11891208465079), powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626)⟩,⟨powerIntervalFromScaled (16143278557980659/1000000000000000000:ℚ) (23686425526,23897820095), powerIntervalFromScaled (76407693448393399/1000000000000000000:ℚ) (231028718200,232311616856)⟩⟩]))

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590)⟩,⟨powerIntervalFromScaled (55115233739137971/500000000000000000:ℚ) (395239695322,397120935716), powerIntervalFromScaled (8401644418906061/50000000000000000:ℚ) (733014504595,735835166229)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8983011916193,8987473333010)⟩,⟨powerIntervalFromScaled (18224598153993939/50000000000000000:ℚ) (2279407065228,2284366141288), powerIntervalFromScaled (207096767241412029/500000000000000000:ℚ) (2748896230207,2754118534789)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14108432803/12848736000:ℚ) (12227269696173,12238710874626), powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148)⟩,⟨powerIntervalFromScaled (203992473303939/50000000000000000:ℚ) (3157299870,3194926493), powerIntervalFromScaled (33776824479462029/500000000000000000:ℚ) (192885429882,194007964594)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070)⟩,⟨powerIntervalFromScaled (12487469900898957/100000000000000000:ℚ) (474493223751,476623652824), powerIntervalFromScaled (31369644774907413/200000000000000000:ℚ) (662649802248,665298370020)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8983011916193,8987473333010), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9095203334984,9099197592379)⟩,⟨powerIntervalFromScaled (75780568318912587/200000000000000000:ℚ) (2412649921831,2417697005660), powerIntervalFromScaled (40572232881951043/100000000000000000:ℚ) (2666918830541,2672104293458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (57181305653/51394944000:ℚ) (12578168010627,12591594469148), powerIntervalFromScaled (115110185747/102789888000:ℚ) (12755609873494,12770057760276)⟩,⟨powerIntervalFromScaled (2363364960972587/200000000000000000:ℚ) (14996487139,15140494318), powerIntervalFromScaled (4620671937611043/100000000000000000:ℚ) (110570113711,111304588450)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823)⟩,⟨powerIntervalFromScaled (31210405823024551/250000000000000000:ℚ) (474309099850,476438973998), powerIntervalFromScaled (78819332891623193/500000000000000000:ℚ) (667548207951,670209099640)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9095203334984,9099197592379), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296)⟩,⟨powerIntervalFromScaled (190671091234726807/500000000000000000:ℚ) (2435440745716,2440501782154), powerIntervalFromScaled (102211034640175449/250000000000000000:ℚ) (2697037431005,2702236854239)⟩⟩,
    ⟨⟨powerIntervalFromScaled (115110185747/102789888000:ℚ) (12755609873494,12770057760276), powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453)⟩,⟨powerIntervalFromScaled (3760584876876807/500000000000000000:ℚ) (7735905466,7817793289), powerIntervalFromScaled (10700871177425449/250000000000000000:ℚ) (98845702191,99518689630)⟩⟩]))

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528)⟩,⟨powerIntervalFromScaled (31070875679349781/250000000000000000:ℚ) (471205611976,473326116734), powerIntervalFromScaled (39476436848286877/250000000000000000:ℚ) (669205911993,671870962293)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9321831372714,9324862582038)⟩,⟨powerIntervalFromScaled (96077111563963123/250000000000000000:ℚ) (2463246098285,2468323732772), powerIntervalFromScaled (103123113210575219/250000000000000000:ℚ) (2732371400986,2737586571884)⟩⟩,
    ⟨⟨powerIntervalFromScaled (567930197/503872000:ℚ) (12934381941783,12949870591453), powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194)⟩,⟨powerIntervalFromScaled (922817085063123/250000000000000000:ℚ) (2726649993,2759739144), powerIntervalFromScaled (9967137809450219/250000000000000000:ℚ) (89076039304,89696228662)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659)⟩,⟨powerIntervalFromScaled (123197216004239571/1000000000000000000:ℚ) (465183782115,467286020910), powerIntervalFromScaled (78823009291495321/500000000000000000:ℚ) (667593827336,670254833550)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9321831372714,9324862582038), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822)⟩,⟨powerIntervalFromScaled (193902538500354679/500000000000000000:ℚ) (2496151426237,2501248107208), powerIntervalFromScaled (416670377314860429/1000000000000000000:ℚ) (2773013518581,2778245972569)⟩⟩,
    ⟨⟨powerIntervalFromScaled (116605334629/102789888000:ℚ) (13114485507777,13131034361194), powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455)⟩,⟨powerIntervalFromScaled (165244268704679/500000000000000000:ℚ) (79461978,80845294), powerIntervalFromScaled (37404963808560429/1000000000000000000:ℚ) (81128864305,81704942925)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504)⟩,⟨powerIntervalFromScaled (30394933351858377/250000000000000000:ℚ) (456262974154,458337941874), powerIntervalFromScaled (156856132733341439/1000000000000000000:ℚ) (662698757070,665347448271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9551457556056,9553487072837)⟩,⟨powerIntervalFromScaled (391835415333358561/1000000000000000000:ℚ) (2534250769176,2539368706723), powerIntervalFromScaled (105345231553541623/250000000000000000:ℚ) (2819064723690,2824315703208)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11735290907/10278988800:ℚ) (13295921856691,13313550460455), powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (8853919058766623/250000000000000000:ℚ) (74886367705,75426995146)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (119428111136381199/1000000000000000000:ℚ) (444481615443,446520172436), powerIntervalFromScaled (77766420117696523/500000000000000000:ℚ) (654523744828,657151750361)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9551457556056,9553487072837), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (198201352477403477/500000000000000000:ℚ) (2577646777128,2582787900997), powerIntervalFromScaled (426627027940018801/1000000000000000000:ℚ) (2870634090715,2875904503591)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39366827837/34263296000:ℚ) (13478692266754,13497420272723), powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (33903556870218801/1000000000000000000:ℚ) (70248718909,70762514226)⟩⟩]))

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  by decide +kernel

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769)⟩,⟨powerIntervalFromScaled (98744747164920279/1000000000000000000:ℚ) (336392338647,338073574396), powerIntervalFromScaled (84307412809213229/500000000000000000:ℚ) (736736843793,739566323337)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423)⟩,⟨powerIntervalFromScaled (194909662258086771/500000000000000000:ℚ) (2515169483525,2520276881231), powerIntervalFromScaled (450406269245179721/1000000000000000000:ℚ) (3108065816129,3113408494381)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3714001811/3212184000:ℚ) (13662798009294,13682645174099), powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (50866132789679721/1000000000000000000:ℚ) (127282196278,128101179459)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670)⟩,⟨powerIntervalFromScaled (45252264019129061/500000000000000000:ℚ) (296074281319,297609850980), powerIntervalFromScaled (40857227992496557/250000000000000000:ℚ) (703777453647,706527875312)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758)⟩,⟨powerIntervalFromScaled (100363327555303443/250000000000000000:ℚ) (2625906447076,2631072094941), powerIntervalFromScaled (232421188079770939/500000000000000000:ℚ) (3255098863654,3260472784341)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20057201139/17131648000:ℚ) (14035020543081,14057165712178), powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (25746669581720939/500000000000000000:ℚ) (129588212538,130418591841)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568)⟩,⟨powerIntervalFromScaled (40036617679662349/500000000000000000:ℚ) (247446608155,248795570179), powerIntervalFromScaled (156061112316695433/1000000000000000000:ℚ) (657783430769,660419702388)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224)⟩,⟨powerIntervalFromScaled (415233879117704567/1000000000000000000:ℚ) (2759018032514,2764244634436), powerIntervalFromScaled (240769805147437651/500000000000000000:ℚ) (3427827839120,3433226018760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (30459588929/25697472000:ℚ) (14412599493640,14437122939062), powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (27041272968037651/500000000000000000:ℚ) (139245565522,140123024180)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120)⟩,⟨powerIntervalFromScaled (6743093254341787/100000000000000000:ℚ) (192372282880,193492588797), powerIntervalFromScaled (146488947541919423/1000000000000000000:ℚ) (599524752837,602009582972)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939)⟩,⟨powerIntervalFromScaled (431228791576180577/1000000000000000000:ℚ) (2916113188435,2921399608482), powerIntervalFromScaled (50050251562648213/100000000000000000:ℚ) (3627398131744,3632808443673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (61666752299/51394944000:ℚ) (14795544791128,14822527606313), powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (5865310701078213/100000000000000000:ℚ) (156820605513,157781247393)⟩⟩]))

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  by decide +kernel

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894)⟩,⟨powerIntervalFromScaled (1149986758430457/250000000000000000:ℚ) (3764099754,3807973844), powerIntervalFromScaled (166057821878180397/1000000000000000000:ℚ) (720425806534,723216439415)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681)⟩,⟨powerIntervalFromScaled (424535025343119603/1000000000000000000:ℚ) (2850034062618,2855296877356), powerIntervalFromScaled (142415830964644543/250000000000000000:ℚ) (4384825692277,4390141970573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1040238779/856582400:ℚ) (15183866262653,15213390355230), powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (28295529870744543/250000000000000000:ℚ) (410841668209,412773682085)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6816539724241021/50000000000000000:ℚ) (539609430503,541929788568)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617)⟩,⟨powerIntervalFromScaled (23358806046323979/50000000000000000:ℚ) (3279070089216,3284448165901), powerIntervalFromScaled (624022662077905457/1000000000000000000:ℚ) (5011234387408,5016325560902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31954737811/25697472000:ℚ) (15976676534712,16011532126507), powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (137557546467005457/1000000000000000000:ℚ) (546738303040,549078724125)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24366774148074853/250000000000000000:ℚ) (330034573836,331693336163)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840)⟩,⟨powerIntervalFromScaled (129748059425250147/250000000000000000:ℚ) (3825406069133,3830812459407), powerIntervalFromScaled (343807163098351/500000000000000:ℚ) (5776853968356,5781514738056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8175578063/6424368000:ℚ) (16791106951134,16831631268863), powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (85100826076701/500000000000000:ℚ) (746917272095,749770727122)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29625803566182873/200000000000000000:ℚ) (609384456711,611895482102)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509)⟩,⟨powerIntervalFromScaled (290062645743280087/500000000000000000:ℚ) (4503310984475,4508594234450), powerIntervalFromScaled (152112140038962873/200000000000000000:ℚ) (6696491372176,6700439187788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11149962231/8565824000:ℚ) (17627232643787,17673769182320), powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (42246605763662873/200000000000000000:ℚ) (1024937916031,1028375119390)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19584641556706,19645965383975)⟩,⟨powerIntervalFromScaled (8230477770027583/1000000000000000000:ℚ) (8827857218,8919572692), powerIntervalFromScaled (217751260446307347/1000000000000000000:ℚ) (1071606677956,1075130026925)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948)⟩,⟨powerIntervalFromScaled (650707366072727583/1000000000000000000:ℚ) (5328296514367,5333228907275), powerIntervalFromScaled (842976225508107347/1000000000000000000:ℚ) (7785935955061,7788800320134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17098730567/12848736000:ℚ) (18485127298335,18538025718301), powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744)⟩,⟨powerIntervalFromScaled (30379091893127583/1000000000000000000:ℚ) (59813004603,60264716124), powerIntervalFromScaled (260762406646407347/1000000000000000000:ℚ) (1395503782889,1399548738686)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19584641556706,19645965383975), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (148457922164812769/500000000000000000:ℚ) (1687899445285,1692318716021)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (467484214756662769/500000000000000000:ℚ) (9061792869144,9063105060929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1397801423/1027898880:ℚ) (19364863213493,19424479242744), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (159446839325462769/500000000000000000:ℚ) (1874060224398,1878678003338)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T26Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T26Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T26Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T26Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T26Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T26Pack4Fast.wy smallRowParametersB5T26Pack4Fast.wz smallRowParametersB5T26Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1

end

section

open HlawkaSchatten.Threshold
namespace HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
set_option Elab.async false

def smallRowParametersB5T27Pack4Fast : SmallRowTriangleParameters := ⟨(⟨(63/20:ℚ), (79/25:ℚ)⟩ : RatInterval),⟨![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)],![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)]⟩,(9518650273129/8000000000000:ℚ),(4598434273129/8000000000000:ℚ),(-343533/1000000:ℚ)⟩

private def firstLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8274787447932,8282045313638), powerIntervalFromScaled (1262888051/1606092000:ℚ) (5949548102316,5963868182448)⟩,⟨powerIntervalFromScaled (297477405115687231/500000000000000000:ℚ) (4672968011969,4678196023181), powerIntervalFromScaled (1110757515196272417/1000000000000000000:ℚ) (11661093784800,11663731695701)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (134876767/377904000:ℚ) (1080239919878,1091426931107)⟩,⟨powerIntervalFromScaled (54011995993787231/500000000000000000:ℚ) (383702602188,385545715254), powerIntervalFromScaled (469157913089572417/1000000000000000000:ℚ) (3299469995524,3304851406069)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (298356143/535364000:ℚ) (2828429584963,2845014689164)⟩,⟨powerIntervalFromScaled (141421479248037231/500000000000000000:ℚ) (1571991506074,1576272109661), powerIntervalFromScaled (728742455719072417/1000000000000000000:ℚ) (6290063580983,6294350992414)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (1262888051/1606092000:ℚ) (5949548102316,5963868182448), powerIntervalFromScaled (527248807/803046000:ℚ) (4030086746187,4047078631346)⟩,⟨powerIntervalFromScaled (136886476284337127/200000000000000000:ℚ) (5737729973494,5742416530755), powerIntervalFromScaled (279571719139949853/250000000000000000:ℚ) (11776915929211,11779751401720)⟩⟩,
    ⟨⟨powerIntervalFromScaled (134876767/377904000:ℚ) (1080239919878,1091426931107), powerIntervalFromScaled (273875517/1070728000:ℚ) (526026894617,533247967457)⟩,⟨powerIntervalFromScaled (66805279252937127/200000000000000000:ℚ) (2005780848055,2010522467511), powerIntervalFromScaled (157760687856424853/250000000000000000:ℚ) (5094046058709,5099098531271)⟩⟩,
    ⟨⟨powerIntervalFromScaled (298356143/535364000:ℚ) (2828429584963,2845014689164), powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619)⟩,⟨powerIntervalFromScaled (88196640337557127/200000000000000000:ℚ) (3013262393627,3018579534269), powerIntervalFromScaled (201600381807849853/250000000000000000:ℚ) (7296034002745,7299415305156)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (527248807/803046000:ℚ) (4030086746187,4047078631346), powerIntervalFromScaled (846107177/1606092000:ℚ) (2504809568867,2520914777591)⟩,⟨powerIntervalFromScaled (770635756948494543/1000000000000000000:ℚ) (6826857796819,6830688901003), powerIntervalFromScaled (1123805197423380397/1000000000000000000:ℚ) (11862032474830,11865014204966)⟩⟩,
    ⟨⟨powerIntervalFromScaled (273875517/1070728000:ℚ) (526026894617,533247967457), powerIntervalFromScaled (198720233/1284873600:ℚ) (177445272268,180788422795)⟩,⟨powerIntervalFromScaled (537899327288594543/1000000000000000000:ℚ) (4031304959515,4036691300520), powerIntervalFromScaled (772422131034480397/1000000000000000000:ℚ) (6850055776570,6853865727461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (28611583/66920500:ℚ) (1595594948848,1609210381619), powerIntervalFromScaled (31885837/107072800:ℚ) (730574163691,739477770166)⟩,⟨powerIntervalFromScaled (593212216430894543/1000000000000000000:ℚ) (4652928782860,4658163796496), powerIntervalFromScaled (880018372450680397/1000000000000000000:ℚ) (8292279717726,8294562238857)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (846107177/1606092000:ℚ) (2504809568867,2520914777591), powerIntervalFromScaled (31885837/80304600:ℚ) (1359978305948,1372598142004)⟩,⟨powerIntervalFromScaled (85317024447121787/100000000000000000:ℚ) (7924270316577,7926980391784), powerIntervalFromScaled (563726886100313229/500000000000000000:ℚ) (11918415805954,11921494917046)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198720233/1284873600:ℚ) (177445272268,180788422795), powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318)⟩,⟨powerIntervalFromScaled (71896679249721787/100000000000000000:ℚ) (6166827163778,6171210037549), powerIntervalFromScaled (446720568360513229/500000000000000000:ℚ) (8478244155173,8480301434638)⟩⟩,
    ⟨⟨powerIntervalFromScaled (31885837/107072800:ℚ) (730574163691,739477770166), powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739)⟩,⟨powerIntervalFromScaled (73840114854811787/100000000000000000:ℚ) (6412582976196,6416771965426), powerIntervalFromScaled (474655035729063229/500000000000000000:ℚ) (9266169124075,9267207132802)⟩⟩]))

private theorem firstLLChecked : firstLL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def firstLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (31885837/80304600:ℚ) (1359978305948,1372598142004), powerIntervalFromScaled (429326303/1606092000:ℚ) (578571301824,586255212707)⟩,⟨powerIntervalFromScaled (931464346636781199/1000000000000000000:ℚ) (9012078182636,9013456052394), powerIntervalFromScaled (56470025890976061/50000000000000000:ℚ) (11948534478210,11951665769228)⟩⟩,
    ⟨⟨powerIntervalFromScaled (85987307/1606092000:ℚ) (17943786208,18476829318), powerIntervalFromScaled (101900903/2141456000:ℚ) (13910180786,14340295009)⟩,⟨powerIntervalFromScaled (872173186953481199/1000000000000000000:ℚ) (8184197372864,8186607999779), powerIntervalFromScaled (49699419327546061/50000000000000000:ℚ) (9912046141205,9912174839759)⟩⟩,
    ⟨⟨powerIntervalFromScaled (44982853/267682000:ℚ) (212287346717,216107495739), powerIntervalFromScaled (20502227/535364000:ℚ) (8701778951,8990348526)⟩,⟨powerIntervalFromScaled (874477394349481199/1000000000000000000:ℚ) (8215895503147,8218268775424), powerIntervalFromScaled (50687572659651061/50000000000000000:ℚ) (10201817492203,10202117526709)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (429326303/1606092000:ℚ) (578571301824,586255212707), powerIntervalFromScaled (650262169/3212184000:ℚ) (317381961159,322492306694)⟩,⟨powerIntervalFromScaled (1022542851116606601/1000000000000000000:ℚ) (10331507623426,10332003576981), powerIntervalFromScaled (43795614054747221/40000000000000000:ℚ) (11418203304234,11420432437269)⟩⟩,
    ⟨⟨powerIntervalFromScaled (101900903/2141456000:ℚ) (13910180786,14340295009), powerIntervalFromScaled (252211471/2569747200:ℚ) (66442930131,68003306890)⟩,⟨powerIntervalFromScaled (984004324311706601/1000000000000000000:ℚ) (9766519037054,9766858157922), powerIntervalFromScaled (41394952480775221/40000000000000000:ℚ) (10514284169243,10515060305532)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20502227/535364000:ℚ) (8701778951,8990348526), powerIntervalFromScaled (1138361/42829120:ℚ) (3953741322,4099801627)⟩,⟨powerIntervalFromScaled (990394674838006601/1000000000000000000:ℚ) (9859585718115,9859790634749), powerIntervalFromScaled (41486554598023221/40000000000000000:ℚ) (10548340157228,10549169018922)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (650262169/3212184000:ℚ) (317381961159,322492306694), powerIntervalFromScaled (110467933/803046000:ℚ) (137768819811,140529007824)⟩,⟨powerIntervalFromScaled (131121511360007743/125000000000000000:ℚ) (10724495358259,10725599519068), powerIntervalFromScaled (275869831257095163/250000000000000000:ℚ) (11549480277229,11551929409950)⟩⟩,
    ⟨⟨powerIntervalFromScaled (252211471/2569747200:ℚ) (66442930131,68003306890), powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070)⟩,⟨powerIntervalFromScaled (127322439048995243/125000000000000000:ℚ) (10272976534361,10273383767778), powerIntervalFromScaled (266146450336470163/250000000000000000:ℚ) (10958833102641,10960310091458)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1138361/42829120:ℚ) (3953741322,4099801627), powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614)⟩,⟨powerIntervalFromScaled (128669107979695243/125000000000000000:ℚ) (10432324132000,10432974045543), powerIntervalFromScaled (267708680056695163/250000000000000000:ℚ) (11053067822168,11054696828729)⟩⟩]))

private theorem firstLRLChecked : firstLRL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def firstLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (110467933/803046000:ℚ) (137768819811,140529007824), powerIntervalFromScaled (46696259/642436800:ℚ) (34732466576,35655054917)⟩,⟨powerIntervalFromScaled (268478797526128061/250000000000000000:ℚ) (11099615673828,11101320208204), powerIntervalFromScaled (138926612016333599/125000000000000000:ℚ) (11671160933157,11673815948856)⟩⟩,
    ⟨⟨powerIntervalFromScaled (477677323/3212184000:ℚ) (163020376985,166156965070), powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679)⟩,⟨powerIntervalFromScaled (259816891344753061/250000000000000000:ℚ) (10579655542789,10580533029954), powerIntervalFromScaled (135132244706221099/125000000000000000:ℚ) (11207785254098,11209666412141)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12240313/133841000:ℚ) (57042590125,58423450614), powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901)⟩,⟨powerIntervalFromScaled (262985335539203061/250000000000000000:ℚ) (10768935715840,10770110005560), powerIntervalFromScaled (136456967041971099/125000000000000000:ℚ) (11368887534209,11371034595342)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (46696259/642436800:ℚ) (34732466576,35655054917), powerIntervalFromScaled (12545429/1606092000:ℚ) (280714347,294671045)⟩,⟨powerIntervalFromScaled (548438038154129441/500000000000000000:ℚ) (11448511619315,11450791347704), powerIntervalFromScaled (894897798183253/800000000000000:ℚ) (11782083275293,11784927601171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (853453743/4282912000:ℚ) (306755392768,311743780679), powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263)⟩,⟨powerIntervalFromScaled (523077981973629441/500000000000000000:ℚ) (10682400564640,10683438548291), powerIntervalFromScaled (867504962368453/800000000000000:ℚ) (11258225281643,11260189327300)⟩⟩,
    ⟨⟨powerIntervalFromScaled (167385983/1070728000:ℚ) (181604348291,185006012901), powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651)⟩,⟨powerIntervalFromScaled (528913184504229441/500000000000000000:ℚ) (10857187710843,10858502066704), powerIntervalFromScaled (877517045926613/800000000000000:ℚ) (11448820539401,11451100784098)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (12545429/1606092000:ℚ) (280714347,294671045), powerIntervalFromScaled (183299579/3212184000:ℚ) (20593960449,21192210732)⟩,⟨powerIntervalFromScaled (1112672069563683307/1000000000000000000:ℚ) (11690510505368,11693198433305), powerIntervalFromScaled (56244634824920293/50000000000000000:ℚ) (11878829313683,11881840012788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1605006583/6424368000:ℚ) (499938106389,506920409263), powerIntervalFromScaled (3859665103/12848736000:ℚ) (744404019678,753410758334)⟩,⟨powerIntervalFromScaled (1039450214803483307/1000000000000000000:ℚ) (10582375821867,10583257539445), powerIntervalFromScaled (53743470937750293/50000000000000000:ℚ) (11114047225986,11115775235273)⟩⟩,
    ⟨⟨powerIntervalFromScaled (118424731/535364000:ℚ) (384373469953,390216358651), powerIntervalFromScaled (306312941/1070728000:ℚ) (669900281440,678336675156)⟩,⟨powerIntervalFromScaled (1046957623121283307/1000000000000000000:ℚ) (10694378240079,10695435028965), powerIntervalFromScaled (54321294119930293/50000000000000000:ℚ) (11289294903574,11291310171558)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (183299579/3212184000:ℚ) (20593960449,21192210732), powerIntervalFromScaled (12240313/100380750:ℚ) (106185913685,108443989796)⟩,⟨powerIntervalFromScaled (278484839768772551/250000000000000000:ℚ) (11709995034929,11712716152372), powerIntervalFromScaled (562815301977662769/500000000000000000:ℚ) (11890230858776,11893261241716)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3859665103/12848736000:ℚ) (744404019678,753410758334), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (254879429587772551/250000000000000000:ℚ) (10286822570201,10287250746847), powerIntervalFromScaled (526624799016212769/500000000000000000:ℚ) (10788534641557,10789739945251)⟩⟩,
    ⟨⟨powerIntervalFromScaled (306312941/1070728000:ℚ) (669900281440,678336675156), powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036)⟩,⟨powerIntervalFromScaled (254879429587772551/250000000000000000:ℚ) (10286822570201,10287250746847), powerIntervalFromScaled (530349985928112769/500000000000000000:ℚ) (10900363065198,10901746331132)⟩⟩]))

private theorem firstLRRChecked : firstLRR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  by decide +kernel

private def firstLR : SmallRowFastTree := .split firstLRL firstLRR

private theorem firstLRChecked : firstLR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split firstLRLChecked firstLRRChecked

private def firstL : SmallRowFastTree := .split firstLL firstLR

private theorem firstLChecked : firstL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split firstLLChecked firstLRChecked

private def firstRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (12240313/100380750:ℚ) (106185913685,108443989796), powerIntervalFromScaled (600080453/3212184000:ℚ) (266835484089,271349790999)⟩,⟨powerIntervalFromScaled (11005550209001/10000000000000:ℚ) (11504730849442,11507104740709), powerIntervalFromScaled (279994412644202449/250000000000000000:ℚ) (11802974414737,11805854568080)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (5158968977/12848736000:ℚ) (1393148534797,1405919314895)⟩,⟨powerIntervalFromScaled (1974196137021/2000000000000:ℚ) (9811540182423,9811814543552), powerIntervalFromScaled (256606672992952449/250000000000000000:ℚ) (10388966661802,10389550185990)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18788821/53536400:ℚ) (1041695499735,1052660397036), powerIntervalFromScaled (445239899/1070728000:ℚ) (1502644402877,1515887838852)⟩,⟨powerIntervalFromScaled (2440253040287/2500000000000:ℚ) (9651809451554,9652312194087), powerIntervalFromScaled (256606672992952449/250000000000000000:ℚ) (10388966661802,10389550185990)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (600080453/3212184000:ℚ) (266835484089,271349790999), powerIntervalFromScaled (80847089/321218400:ℚ) (508002887681,515059665262)⟩,⟨powerIntervalFromScaled (53950540203994707/50000000000000000:ℚ) (11176749371542,11178579694836), powerIntervalFromScaled (1113905160954216693/1000000000000000000:ℚ) (11709469105286,11712189326244)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5158968977/12848736000:ℚ) (1393148534797,1405919314895), powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175)⟩,⟨powerIntervalFromScaled (47454379254429707/50000000000000000:ℚ) (9262987535891,9264029863990), powerIntervalFromScaled (1001273855883416693/1000000000000000000:ℚ) (10018641533806,10018668997636)⟩⟩,
    ⟨⟨powerIntervalFromScaled (445239899/1070728000:ℚ) (1502644402877,1515887838852), powerIntervalFromScaled (257351689/535364000:ℚ) (2055209860112,2070319612323)⟩,⟨powerIntervalFromScaled (46174240468689707/50000000000000000:ℚ) (8899191918054,8900717423339), powerIntervalFromScaled (990324269075416693/1000000000000000000:ℚ) (9858558829140,9858765233628)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (80847089/321218400:ℚ) (508002887681,515059665262), powerIntervalFromScaled (1016861327/3212184000:ℚ) (833674356304,843318892436)⟩,⟨powerIntervalFromScaled (844793094815227/800000000000000:ℚ) (10829645551022,10830916080359), powerIntervalFromScaled (553865853179170559/500000000000000000:ℚ) (11614650730840,11617209897790)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2904310457/6424368000:ℚ) (1799945175750,1814291855175), powerIntervalFromScaled (126632801/251936000:ℚ) (2263147834896,2278769323093)⟩,⟨powerIntervalFromScaled (729957060362667/800000000000000:ℚ) (8743777673515,8745502989104), powerIntervalFromScaled (489268738775720559/500000000000000000:ℚ) (9687124659585,9687577240606)⟩⟩,
    ⟨⟨powerIntervalFromScaled (257351689/535364000:ℚ) (2055209860112,2070319612323), powerIntervalFromScaled (584166857/1070728000:ℚ) (2701548370023,2717966942333)⟩,⟨powerIntervalFromScaled (694821250823467/800000000000000:ℚ) (8134111693372,8136580976074), powerIntervalFromScaled (476505504557620559/500000000000000000:ℚ) (9319143920331,9320109774498)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (1016861327/3212184000:ℚ) (833674356304,843318892436), powerIntervalFromScaled (306312941/803046000:ℚ) (1247032669900,1259109736003)⟩,⟨powerIntervalFromScaled (129013628881428901/125000000000000000:ℚ) (10473214842422,10473927611610), powerIntervalFromScaled (275392655230671939/250000000000000000:ℚ) (11520265929025,11522665911864)⟩⟩,
    ⟨⟨powerIntervalFromScaled (126632801/251936000:ℚ) (2263147834896,2278769323093), powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480)⟩,⟨powerIntervalFromScaled (109749343950466401/125000000000000000:ℚ) (8264357427507,8266673243047), powerIntervalFromScaled (239655818265871939/250000000000000000:ℚ) (9399659891087,9400515232552)⟩⟩,
    ⟨⟨powerIntervalFromScaled (584166857/1070728000:ℚ) (2701548370023,2717966942333), powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031)⟩,⟨powerIntervalFromScaled (101494738268578901/125000000000000000:ℚ) (7369806411406,7373112882116), powerIntervalFromScaled (228695804887696939/250000000000000000:ℚ) (8776606955270,8778290398863)⟩⟩]))

private theorem firstRLLChecked : firstRLL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def firstRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (306312941/803046000:ℚ) (1247032669900,1259109736003), powerIntervalFromScaled (1433642201/3212184000:ℚ) (1750746157469,1764927126726)⟩,⟨powerIntervalFromScaled (251914298242104837/250000000000000000:ℚ) (10112220184386,10112386284533), powerIntervalFromScaled (136935190513879757/125000000000000000:ℚ) (11427223773846,11429467952868)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1776981197/3212184000:ℚ) (2783723030779,2800252530480), powerIntervalFromScaled (310303069/513949440:ℚ) (3362558550826,3379568072042)⟩,⟨powerIntervalFromScaled (211548274609204837/250000000000000000:ℚ) (7829505847531,7832322003613), powerIntervalFromScaled (117726561002892257/125000000000000000:ℚ) (9159143937765,9160326361774)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10212974/16730125:ℚ) (3443583097021,3460620985031), powerIntervalFromScaled (144618763/214145600:ℚ) (4283053033087,4299899420174)⟩,⟨powerIntervalFromScaled (188539990905904837/250000000000000000:ℚ) (6614084509706,6618104182671), powerIntervalFromScaled (109478310174867257/125000000000000000:ℚ) (8234472441090,8236823737906)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (1433642201/3212184000:ℚ) (1750746157469,1764927126726), powerIntervalFromScaled (821016319/1606092000:ℚ) (2347122520845,2362925052484)⟩,⟨powerIntervalFromScaled (39312906586144779/40000000000000000:ℚ) (9749340508240,9749704259003), powerIntervalFromScaled (1089500729252393399/1000000000000000000:ℚ) (11336069260613,11338161879872)⟩⟩,
    ⟨⟨powerIntervalFromScaled (310303069/513949440:ℚ) (3362558550826,3379568072042), powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834)⟩,⟨powerIntervalFromScaled (32694684864744779/40000000000000000:ℚ) (7441850851621,7445083196872), powerIntervalFromScaled (928319489916693399/1000000000000000000:ℚ) (8967534067561,8968970442608)⟩⟩,
    ⟨⟨powerIntervalFromScaled (144618763/214145600:ℚ) (4283053033087,4299899420174), powerIntervalFromScaled (396278647/535364000:ℚ) (5221547774579,5237279369472)⟩,⟨powerIntervalFromScaled (27815489318192779/40000000000000000:ℚ) (5872780766278,5877376666795), powerIntervalFromScaled (836270041690593399/1000000000000000000:ℚ) (7695354837052,7698318279886)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (821016319/1606092000:ℚ) (2347122520845,2362925052484), powerIntervalFromScaled (74016923/128487360:ℚ) (3038201272468,3055004364886)⟩,⟨powerIntervalFromScaled (47886942994613939/50000000000000000:ℚ) (9386957126152,9387829970353), powerIntervalFromScaled (270913054993650449/250000000000000000:ℚ) (11247154683622,11249100508482)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1401204777/2141456000:ℚ) (4000476284193,4017480482834), powerIntervalFromScaled (9056880599/12848736000:ℚ) (4698242083642,4714701572372)⟩,⟨powerIntervalFromScaled (39588456957183939/50000000000000000:ℚ) (7102890417704,7106462420996), powerIntervalFromScaled (229579210909950449/250000000000000000:ℚ) (8826322316070,8827942007429)⟩⟩,
    ⟨⟨powerIntervalFromScaled (396278647/535364000:ℚ) (5221547774579,5237279369472), powerIntervalFromScaled (862020773/1070728000:ℚ) (6260533085574,6274121567255)⟩,⟨powerIntervalFromScaled (31791356982768939/50000000000000000:ℚ) (5150730860353,5155755699879), powerIntervalFromScaled (199052423650300449/250000000000000000:ℚ) (7161330584093,7164845690489)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (74016923/128487360:ℚ) (3038201272468,3055004364886), powerIntervalFromScaled (257351689/401523000:ℚ) (3825813945842,3842869884507)⟩,⟨powerIntervalFromScaled (233126929002238123/250000000000000000:ℚ) (9026872059094,9028230426661), powerIntervalFromScaled (1077952656298818801/1000000000000000000:ℚ) (11160717997014,11162522111706)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9056880599/12848736000:ℚ) (4698242083642,4714701572372), powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619)⟩,⟨powerIntervalFromScaled (192401232224438123/250000000000000000:ℚ) (6813482763583,6817326011333), powerIntervalFromScaled (911948575181418801/1000000000000000000:ℚ) (8736790198391,8738524402802)⟩⟩,
    ⟨⟨powerIntervalFromScaled (862020773/1070728000:ℚ) (6260533085574,6274121567255), powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366)⟩,⟨powerIntervalFromScaled (143906459580763123/250000000000000000:ℚ) (4452230286063,4457528343867), powerIntervalFromScaled (755719474988218801/1000000000000000000:ℚ) (6634132720978,6638135050321)⟩⟩]))

private theorem firstRLRChecked : firstRLR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  by decide +kernel

private def firstRL : SmallRowFastTree := .split firstRLL firstRLR

private theorem firstRLChecked : firstRL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split firstRLLChecked firstRLRChecked

private def firstRRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (257351689/401523000:ℚ) (3825813945842,3842869884507), powerIntervalFromScaled (2267203949/3212184000:ℚ) (4711625652282,4728069761957)⟩,⟨powerIntervalFromScaled (453605364681386771/500000000000000000:ℚ) (8670368641386,8672186930644), powerIntervalFromScaled (536206999443670939/500000000000000000:ℚ) (11076923990437,11078591669617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1213316567/1606092000:ℚ) (5456573517650,5471897755619), powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571)⟩,⟨powerIntervalFromScaled (375524056700686771/500000000000000000:ℚ) (6574137912271,6578191876556), powerIntervalFromScaled (454669020853270939/500000000000000000:ℚ) (8700172288107,8701952940162)⟩⟩,
    ⟨⟨powerIntervalFromScaled (232871063/267682000:ℚ) (7401370272347,7411688661366), powerIntervalFromScaled (1000947731/1070728000:ℚ) (8645331238795,8651159421587)⟩,⟨powerIntervalFromScaled (257450881699886771/500000000000000000:ℚ) (3781313585793,3786722181266), powerIntervalFromScaled (357429183118420939/500000000000000000:ℚ) (6115266034610,6119687779992)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (2267203949/3212184000:ℚ) (4711625652282,4728069761957), powerIntervalFromScaled (1237797193/1606092000:ℚ) (5697165047360,5712023827838)⟩,⟨powerIntervalFromScaled (881915220056304567/1000000000000000000:ℚ) (8318479899221,8320731053853), powerIntervalFromScaled (106704502089538213/100000000000000000:ℚ) (10995888062642,10997424685899)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3452061491/4282912000:ℚ) (6276146081007,6289695921571), powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178)⟩,⟨powerIntervalFromScaled (736248782022304567/1000000000000000000:ℚ) (6385215528116,6389426802670), powerIntervalFromScaled (91059297802288213/100000000000000000:ℚ) (8717769165232,8719527524870)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1000947731/1070728000:ℚ) (8645331238795,8651159421587), powerIntervalFromScaled (107041121/107072800:ℚ) (9993610431584,9993640003513)⟩,⟨powerIntervalFromScaled (453753602488804567/1000000000000000000:ℚ) (3141966291619,3147317063056), powerIntervalFromScaled (67367446224408213/100000000000000000:ℚ) (5606081742376,5610852178954)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (1237797193/1606092000:ℚ) (5697165047360,5712023827838), powerIntervalFromScaled (2683984823/3212184000:ℚ) (6783846695396,6796044728770)⟩,⟨powerIntervalFromScaled (856678192834219603/1000000000000000000:ℚ) (7972052241104,7974708196270), powerIntervalFromScaled (265463060253069543/250000000000000000:ℚ) (10917690921965,10919101914996)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1100583641/1284873600:ℚ) (7157598251674,7168688208178), powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267)⟩,⟨powerIntervalFromScaled (725339071484519603/1000000000000000000:ℚ) (6247071179550,6251392300404), powerIntervalFromScaled (228952230145219543/250000000000000000:ℚ) (8791028592047,8792693584589)⟩⟩,
    ⟨⟨powerIntervalFromScaled (107041121/107072800:ℚ) (9993610431584,9993640003513), powerIntervalFromScaled (1139874689/1070728000:ℚ) (11440173037269,11447334485899)⟩,⟨powerIntervalFromScaled (391549217121319603/1000000000000000000:ℚ) (2531539259709,2536655712428), powerIntervalFromScaled (158051925647469543/250000000000000000:ℚ) (5107829899501,5112875737510)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (2683984823/3212184000:ℚ) (6783846695396,6796044728770), powerIntervalFromScaled (144618763/160609200:ℚ) (7972988229957,7981354129983)⟩,⟨powerIntervalFromScaled (41577443239493979/50000000000000000:ℚ) (7631787599586,7634819638726), powerIntervalFromScaled (1056840530398605457/1000000000000000000:ℚ) (10842388164711,10843678957941)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11655488347/12848736000:ℚ) (8101535666188,8109435942267), powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495)⟩,⟨powerIntervalFromScaled (35921849236933979/50000000000000000:ℚ) (6160170311641,6164558239677), powerIntervalFromScaled (925071633319405457/1000000000000000000:ℚ) (8921604666379,8923101026086)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139874689/1070728000:ℚ) (11440173037269,11447334485899), powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847)⟩,⟨powerIntervalFromScaled (16446363225173979/50000000000000000:ℚ) (1961079334416,1965780396455), powerIntervalFromScaled (591207896211305457/1000000000000000000:ℚ) (4629913626467,4635156525944)⟩⟩]))

private theorem firstRRLChecked : firstRRL.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  by decide +kernel

private def firstRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (144618763/160609200:ℚ) (7972988229957,7981354129983), powerIntervalFromScaled (3100765697/3212184000:ℚ) (9265823825947,9269095424475)⟩,⟨powerIntervalFromScaled (201642599809375147/250000000000000000:ℚ) (7298272653848,7301651701521), powerIntervalFromScaled (526006762135551/500000000000000:ℚ) (10770016779053,10771192778113)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1025428357/1070728000:ℚ) (9108534609514,9112472930495), powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329)⟩,⟨powerIntervalFromScaled (178891361338025147/250000000000000000:ℚ) (6124130148452,6128545256531), powerIntervalFromScaled (469229443157701/500000000000000:ℚ) (9111400465410,9112646721662)⟩⟩,
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847), powerIntervalFromScaled (1278801647/1070728000:ℚ) (14649292761250,14675330767264)⟩,⟨powerIntervalFromScaled (66486716239650147/250000000000000000:ℚ) (1436341166228,1440443427140), powerIntervalFromScaled (275068919980401/500000000000000:ℚ) (4166396483702,4171761222158)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (3100765697/3212184000:ℚ) (9265823825947,9269095424475), powerIntervalFromScaled (1654578067/1606092000:ℚ) (10660343895905,10663514981102)⟩,⟨powerIntervalFromScaled (390732015813630087/500000000000000000:ℚ) (6967856903872,6971557664598), powerIntervalFromScaled (209474782120462873/200000000000000000:ℚ) (10700599711163,10701666275712)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12954792221/12848736000:ℚ) (10178308237940,10179144963329), powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560)⟩,⟨powerIntervalFromScaled (358213128840730087/500000000000000000:ℚ) (6134926998769,6139333996894), powerIntervalFromScaled (191225093880602873/200000000000000000:ℚ) (9363798164354,9364702853599)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1278801647/1070728000:ℚ) (14649292761250,14675330767264), powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679)⟩,⟨powerIntervalFromScaled (101328666584780087/500000000000000000:ℚ) (964553218820,967874291840), powerIntervalFromScaled (101805403414402873/200000000000000000:ℚ) (3718272556399,3723682990018)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654578067/1606092000:ℚ) (10660343895905,10663514981102), powerIntervalFromScaled (3517546571/3212184000:ℚ) (12156114979826,12167159286478)⟩,⟨powerIntervalFromScaled (756111087519727583/1000000000000000000:ℚ) (6639170099028,6643168056560), powerIntervalFromScaled (1043240746889407347/1000000000000000000:ℚ) (10638879823624,10639849645502)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6802222079/6424368000:ℚ) (11307428556595,11313892720560), powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283)⟩,⟨powerIntervalFromScaled (721498801339227583/1000000000000000000:ℚ) (6198672480960,6203031030136), powerIntervalFromScaled (978532280820407347/1000000000000000000:ℚ) (9687049285991,9687501974274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (674132563/535364000:ℚ) (16413708041430,16451581965679), powerIntervalFromScaled (283545721/214145600:ℚ) (18285842543846,18337246169454)⟩,⟨powerIntervalFromScaled (139102399222127583/1000000000000000000:ℚ) (555757851709,558123460706), powerIntervalFromScaled (467904332336907347/1000000000000000000:ℚ) (3286561385890,3291940708457)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (3517546571/3212184000:ℚ) (12156114979826,12167159286478), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (519884251008812769/500000000000000000:ℚ) (10587116743676,10588005836513)⟩⟩,
    ⟨⟨powerIntervalFromScaled (950273073/856582400:ℚ) (12500300241521,12513282148283), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (502674987924062769/500000000000000000:ℚ) (10078365001432,10078480797296)⟩⟩,
    ⟨⟨powerIntervalFromScaled (283545721/214145600:ℚ) (18285842543846,18337246169454), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (213397872807812769/500000000000000000:ℚ) (2872297511359,2877568528268)⟩⟩]))

private theorem firstRRRChecked : firstRRR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def firstRR : SmallRowFastTree := .split firstRRL firstRRR

private theorem firstRRChecked : firstRR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split firstRRLChecked firstRRRChecked

private def firstR : SmallRowFastTree := .split firstRL firstRR

private theorem firstRChecked : firstR.check smallRowParametersB5T27Pack4Fast false (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split firstRLChecked firstRRChecked

private def first : SmallRowFastTree := .split firstL firstR

private theorem firstChecked : first.check smallRowParametersB5T27Pack4Fast false smallRowRayRoot=true :=
  SmallRowFastTree.check_split firstLChecked firstRChecked

private def secondLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (183909811/200761500:ℚ) (8274787447932,8282045313638), powerIntervalFromScaled (747879557/803046000:ℚ) (8575058194225,8581163239874)⟩,⟨powerIntervalFromScaled (544925760960727583/1000000000000000000:ℚ) (4108691595369,4114066361321), powerIntervalFromScaled (429058161993812769/500000000000000000:ℚ) (7991667429243,7994301045463)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/401523000:ℚ) (1851535555624,1866049292571), powerIntervalFromScaled (3224389291/6424368000:ℚ) (2255967554794,2271572899343)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (113578644967262769/500000000000000000:ℚ) (1140102081694,1143746480755)⟩⟩,
    ⟨⟨powerIntervalFromScaled (183909811/267682000:ℚ) (4445178201048,4461894718866), powerIntervalFromScaled (1565222593/2141456000:ℚ) (5081040042978,5096991953906)⟩,⟨powerIntervalFromScaled (161964836272327583/1000000000000000000:ℚ) (694559492077,697287400643), powerIntervalFromScaled (254849597695412769/500000000000000000:ℚ) (3725468542242,3730878844965)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (747879557/803046000:ℚ) (8575058194225,8581163239874), powerIntervalFromScaled (25337329/26768200:ℚ) (8881084257341,8885964497111)⟩,⟨powerIntervalFromScaled (83901440276875147/250000000000000000:ℚ) (2019691072485,2024445012082), powerIntervalFromScaled (121434548581622873/200000000000000000:ℚ) (4814234878779,4819409974632)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3224389291/6424368000:ℚ) (2255967554794,2271572899343), powerIntervalFromScaled (1753110803/3212184000:ℚ) (2703580684971,2720002139018)⟩,⟨powerIntervalFromScaled (1884698580237127/200000000000000000:ℚ) (10764277569,10872941472), powerIntervalFromScaled (74075825708899853/250000000000000000:ℚ) (1682800124703,1687213547230)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1565222593/2141456000:ℚ) (5081040042978,5096991953906), powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (59264968434822873/200000000000000000:ℚ) (1682979353521,1687392981983)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (25337329/26768200:ℚ) (8881084257341,8885964497111), powerIntervalFromScaled (49037531/50190375:ℚ) (9510462009929,9512672244310)⟩,⟨powerIntervalFromScaled (6373065646286771/500000000000000000:ℚ) (16755563308,16913705030), powerIntervalFromScaled (431112424369205457/1000000000000000000:ℚ) (2914960340369,2920246367602)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1753110803/3212184000:ℚ) (2703580684971,2720002139018), powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036)⟩,⟨powerIntervalFromScaled (145383350958194543/1000000000000000000:ℚ) (592907052865,595374167320), powerIntervalFromScaled (302502112972213229/500000000000000000:ℚ) (4789064553458,4794249528645)⟩⟩,
    ⟨⟨powerIntervalFromScaled (829583349/1070728000:ℚ) (5762761845247,5777485489771), powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (149543054958413229/500000000000000000:ℚ) (1706005958530,1710445812237)⟩⟩])

private theorem secondLLChecked : secondLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) false)=true :=
  by decide +kernel

private def secondLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (49037531/50190375:ℚ) (9510462009929,9512672244310), powerIntervalFromScaled (265613603/267682000:ℚ) (9833843040302,9834605888611)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (109853372406718801/1000000000000000000:ℚ) (393260284253,395135018867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1606092000:ℚ) (3730645791026,3747714491036), powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774)⟩,⟨powerIntervalFromScaled (440809125076981199/1000000000000000000:ℚ) (3011519834400,3016836465017), powerIntervalFromScaled (30953806225826061/50000000000000000:ℚ) (4953142527508,4958259651615)⟩⟩,
    ⟨⟨powerIntervalFromScaled (461763727/535364000:ℚ) (7265484912070,7276238044726), powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596)⟩,⟨powerIntervalFromScaled (64083191894781199/1000000000000000000:ℚ) (178542416061,179601874259), powerIntervalFromScaled (13279610620606061/50000000000000000:ℚ) (1433535712115,1437634091496)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (265613603/267682000:ℚ) (9833843040302,9834605888611), powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997712917571,9997723504714)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2115221042711221/40000000000000000:ℚ) (134734819415,135590415761)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/6424368000:ℚ) (4311155033195,4327980913774), powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728)⟩,⟨powerIntervalFromScaled (527312913527906601/1000000000000000000:ℚ) (3915596202823,3920995765227), powerIntervalFromScaled (24205973071139221/40000000000000000:ℚ) (4790747454219,4795931774920)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1940999013/2141456000:ℚ) (8087287894940,8095240245596), powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108)⟩,⟨powerIntervalFromScaled (138574410489906601/1000000000000000000:ℚ) (552669946599,555026956805), powerIntervalFromScaled (9101441624159221/40000000000000000:ℚ) (1142888272665,1146537464910)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (1605921931/1606092000:ℚ) (9997712917571,9997723504714), powerIntervalFromScaled (42987789/42829120:ℚ) (10079820733668,10080193477572)⟩,⟨powerIntervalFromScaled (3396982642720243/125000000000000000:ℚ) (50803833548,51199790362), powerIntervalFromScaled (27551121207287381/500000000000000000:ℚ) (143108888732,144004899974)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8985269417/12848736000:ℚ) (4618369828027,4634917414728), powerIntervalFromScaled (18252371149/25697472000:ℚ) (4776242863956,4792610257570)⟩,⟨powerIntervalFromScaled (69491772892745243/125000000000000000:ℚ) (4230869221703,4236221368206), powerIntervalFromScaled (296518275684487381/500000000000000000:ℚ) (4650910212484,4656145924461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3975942131/4282912000:ℚ) (8515966644237,8522302445108), powerIntervalFromScaled (8045828367/8565824000:ℚ) (8734770388422,8740242390619)⟩,⟨powerIntervalFromScaled (20146371229632743/125000000000000000:ℚ) (689577391509,692293057368), powerIntervalFromScaled (101638434873987381/500000000000000000:ℚ) (968876479271,972206047675)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (42987789/42829120:ℚ) (10079820733668,10080193477572), powerIntervalFromScaled (404540561/401523000:ℚ) (10162277183317,10163038080700)⟩,⟨powerIntervalFromScaled (301121260876687/8000000000000000:ℚ) (81877340524,82457620961), powerIntervalFromScaled (15812005248045163/250000000000000000:ℚ) (175143633645,176187900554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18252371149/25697472000:ℚ) (4776242863956,4792610257570), powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627)⟩,⟨powerIntervalFromScaled (4469049079335087/8000000000000000:ℚ) (4260974369540,4266320140509), powerIntervalFromScaled (148401451990845163/250000000000000000:ℚ) (4657452559550,4662686003479)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8045828367/8565824000:ℚ) (8734770388422,8740242390619), powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559)⟩,⟨powerIntervalFromScaled (1262648926589487/8000000000000000:ℚ) (668742562430,671406450954), powerIntervalFromScaled (49438263879195163/250000000000000000:ℚ) (930547712021,933800957449)⟩⟩])))

private theorem secondLRLChecked : secondLRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) false)=true :=
  by decide +kernel

private def secondLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489)⟩ ![
    ⟨⟨powerIntervalFromScaled (404540561/401523000:ℚ) (10162277183317,10163038080700), powerIntervalFromScaled (2161629763/2141456000:ℚ) (10203640179752,10204596967461)⟩,⟨powerIntervalFromScaled (12495561675203061/250000000000000000:ℚ) (124054867170,124857797310), powerIntervalFromScaled (62349096002475769/1000000000000000000:ℚ) (171508658457,172536570573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/3212184000:ℚ) (4936969150870,4953128307627), powerIntervalFromScaled (37350239243/51394944000:ℚ) (5018404455701,5034448820282)⟩,⟨powerIntervalFromScaled (141749265354678061/250000000000000000:ℚ) (4354790135048,4360114043435), powerIntervalFromScaled (584879899247175769/1000000000000000000:ℚ) (4557488951557,4562755565721)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1017471559/1070728000:ℚ) (8956557866646,8961128498559), powerIntervalFromScaled (16373489049/17131648000:ℚ) (9068572241601,9072677969985)⟩,⟨powerIntervalFromScaled (40793536612103061/250000000000000000:ℚ) (702170654139,704917164372), powerIntervalFromScaled (182921027669575769/1000000000000000000:ℚ) (830100047095,833141980075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/64:ℚ) (435520272999,441885003489), powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978)⟩ ![
    ⟨⟨powerIntervalFromScaled (2161629763/2141456000:ℚ) (10203640179752,10204596967461), powerIntervalFromScaled (3248564801/3212184000:ℚ) (10245093057898,10246246947744)⟩,⟨powerIntervalFromScaled (53234375267148959/1000000000000000000:ℚ) (136057786051,136919817228), powerIntervalFromScaled (32506309572250999/500000000000000000:ℚ) (182349069832,183425429033)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37350239243/51394944000:ℚ) (5018404455701,5034448820282), powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121)⟩,⟨powerIntervalFromScaled (566211263429448959/1000000000000000000:ℚ) (4345950600476,4351276696537), powerIntervalFromScaled (291768095774800999/500000000000000000:ℚ) (4542156781241,4547428199776)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16373489049/17131648000:ℚ) (9068572241601,9072677969985), powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566)⟩,⟨powerIntervalFromScaled (159362479684948959/1000000000000000000:ℚ) (678270392035,680958075402), powerIntervalFromScaled (89259706479800999/500000000000000000:ℚ) (800999363525,803976822366)⟩⟩])

private theorem secondLRRLLLChecked : secondLRRLLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondLRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/32:ℚ) (375221584658,380967854978), powerIntervalFromScaled (27/128:ℚ) (346874357579,352314614100)⟩ ![
    ⟨⟨powerIntervalFromScaled (3248564801/3212184000:ℚ) (10245093057898,10246246947744), powerIntervalFromScaled (4335499839/4282912000:ℚ) (10265853210561,10267106106548)⟩,⟨powerIntervalFromScaled (29009012653592959/500000000000000000:ℚ) (154339091658,155288172773), powerIntervalFromScaled (64064019780373749/1000000000000000000:ℚ) (178464161590,179523271101)⟩⟩,
    ⟨⟨powerIntervalFromScaled (18816035779/25697472000:ℚ) (5100555692779,5116478066121), powerIntervalFromScaled (75545975431/102789888000:ℚ) (5141900055380,5157758714067)⟩,⟨powerIntervalFromScaled (284476382277642959/500000000000000000:ℚ) (4376814807728,4382133150719), powerIntervalFromScaled (578517756292273749/1000000000000000000:ℚ) (4485039971521,4490328616395)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8233716577/8565824000:ℚ) (9181334626026,9184965903566), powerIntervalFromScaled (33028810413/34263296000:ℚ) (9237996535992,9241386991912)⟩,⟨powerIntervalFromScaled (80294968385392959/500000000000000000:ℚ) (685938202246,688644891890), powerIntervalFromScaled (170439862967573749/1000000000000000000:ℚ) (748449359688,751306405103)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (27/128:ℚ) (346874357579,352314614100), powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453)⟩ ![
    ⟨⟨powerIntervalFromScaled (4335499839/4282912000:ℚ) (10265853210561,10267106106548), powerIntervalFromScaled (1301873983/1284873600:ℚ) (10286635843184,10287988049038)⟩,⟨powerIntervalFromScaled (591610283787571/10000000000000000:ℚ) (158814274634,159784162483), powerIntervalFromScaled (65050249571827583/1000000000000000000:ℚ) (182503728969,183580772338)⟩⟩,
    ⟨⟨powerIntervalFromScaled (75545975431/102789888000:ℚ) (5141900055380,5157758714067), powerIntervalFromScaled (37913903873/51394944000:ℚ) (5183423723731,5199216844770)⟩,⟨powerIntervalFromScaled (5680381488055571/10000000000000000:ℚ) (4366510227806,4371831194975), powerIntervalFromScaled (577445565089927583/1000000000000000000:ℚ) (4472866717893,4478158896497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33028810413/34263296000:ℚ) (9237996535992,9241386991912), powerIntervalFromScaled (16561377259/17131648000:ℚ) (9294845704958,9297992933309)⟩,⟨powerIntervalFromScaled (1581605399516571/10000000000000000:ℚ) (670788557163,673457572130), powerIntervalFromScaled (167835917028727583/1000000000000000000:ℚ) (731755941490,734573615401)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (13/64:ℚ) (319719332193,324856277453), powerIntervalFromScaled (25/128:ℚ) (293749329711,298586098378)⟩ ![
    ⟨⟨powerIntervalFromScaled (1301873983/1284873600:ℚ) (10286635843184,10287988049038), powerIntervalFromScaled (13030980143/12848736000:ℚ) (10307440958938,10308892778642)⟩,⟨powerIntervalFromScaled (60167004583702643/1000000000000000000:ℚ) (162786395630,163774595136), powerIntervalFromScaled (65900597519420241/1000000000000000000:ℚ) (186009687333,187102188474)⟩⟩,
    ⟨⟨powerIntervalFromScaled (37913903873/51394944000:ℚ) (5183423723731,5199216844770), powerIntervalFromScaled (76109640061/102789888000:ℚ) (5225126804690,5240852557391)⟩,⟨powerIntervalFromScaled (566971026708802643/1000000000000000000:ℚ) (4354497176198,4359821157512), powerIntervalFromScaled (576221809464720241/1000000000000000000:ℚ) (4458985501448,4464281650171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16561377259/17131648000:ℚ) (9294845704958,9297992933309), powerIntervalFromScaled (33216698623/34263296000:ℚ) (9351882218041,9354783806528)⟩,⟨powerIntervalFromScaled (155577901795102643/1000000000000000000:ℚ) (654801595133,657430306184), powerIntervalFromScaled (165079611342020241/1000000000000000000:ℚ) (714216567803,716992270330)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (25/128:ℚ) (293749329711,298586098378), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (13030980143/12848736000:ℚ) (10307440958938,10308892778642), powerIntervalFromScaled (543467519/535364000:ℚ) (10328268560995,10329820298788)⟩,⟨powerIntervalFromScaled (30518357196605659/500000000000000000:ℚ) (166245470248,167249499540), powerIntervalFromScaled (8326987431808599/125000000000000000:ℚ) (188975204766,190080704644)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76109640061/102789888000:ℚ) (5225126804690,5240852557391), powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779)⟩,⟨powerIntervalFromScaled (282876074597055659/500000000000000000:ℚ) (4340788609761,4346115971135), powerIntervalFromScaled (71855914359908599/125000000000000000:ℚ) (4443410775695,4448711303297)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33216698623/34263296000:ℚ) (9351882218041,9354783806528), powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152)⟩,⟨powerIntervalFromScaled (76421387628405659/500000000000000000:ℚ) (638004798317,640590543940), powerIntervalFromScaled (20271471693021099/125000000000000000:ℚ) (695860046475,698591142261)⟩⟩]))

private theorem secondLRRLLRChecked : secondLRRLLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondLRRLL : SmallRowFastTree := .split secondLRRLLL secondLRRLLR

private theorem secondLRRLLChecked : secondLRRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondLRRLLLChecked secondLRRLLRChecked

private def secondLRRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (23/128:ℚ) (245334481067,249582087427)⟩ ![
    ⟨⟨powerIntervalFromScaled (543467519/535364000:ℚ) (10328268560995,10329820298788), powerIntervalFromScaled (13055460769/12848736000:ℚ) (10349118652520,10350770612899)⟩,⟨powerIntervalFromScaled (30885471791829441/500000000000000000:ℚ) (169183614235,170201005818), powerIntervalFromScaled (67197019805055477/1000000000000000000:ℚ) (191395363817,192511421009)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9548934047/12848736000:ℚ) (5267009404784,5282665950779), powerIntervalFromScaled (76673304691/102789888000:ℚ) (5309071630210,5324657123470)⟩,⟨powerIntervalFromScaled (282191146263279441/500000000000000000:ℚ) (4325398386388,4330729466655), powerIntervalFromScaled (573322935426155477/1000000000000000000:ℚ) (4426157915653,4431463200291)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4163830341/4282912000:ℚ) (9409106160156,9411759690152), powerIntervalFromScaled (33404586833/34263296000:ℚ) (9466517616019,9468920662574)⟩,⟨powerIntervalFromScaled (74977969308079441/500000000000000000:ℚ) (620427383348,622967468658), powerIntervalFromScaled (159113259888955477/1000000000000000000:ℚ) (676716884405,679400701564)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (23/128:ℚ) (245334481067,249582087427), powerIntervalFromScaled (11/64:ℚ) (222874024918,226833570568)⟩ ![
    ⟨⟨powerIntervalFromScaled (13055460769/12848736000:ℚ) (10349118652520,10350770612899), powerIntervalFromScaled (6533850541/6424368000:ℚ) (10369991236678,10371743724396)⟩,⟨powerIntervalFromScaled (62370505143344637/1000000000000000000:ℚ) (171594948741,172623250410), powerIntervalFromScaled (33822426916011029/500000000000000000:ℚ) (193267090240,194391281342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (76673304691/102789888000:ℚ) (5309071630210,5324657123470), powerIntervalFromScaled (38477568503/51394944000:ℚ) (5351313586835,5366826173694)⟩,⟨powerIntervalFromScaled (562862260213544637/1000000000000000000:ℚ) (4308341277724,4313676385651), powerIntervalFromScaled (285824778031511029/500000000000000000:ℚ) (4407243233450,4412553619768)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33404586833/34263296000:ℚ) (9466517616019,9468920662574), powerIntervalFromScaled (16749265469/17131648000:ℚ) (9524116670142,9526266802000)⟩,⟨powerIntervalFromScaled (146918197382944637/1000000000000000000:ℚ) (602100363376,604592059291), powerIntervalFromScaled (77952478741061029/500000000000000000:ℚ) (656819347223,659453176551)⟩⟩])

private theorem secondLRRLRLLChecked : secondLRRLRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false) false)=true :=
  by decide +kernel

private def secondLRRLRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/64:ℚ) (222874024918,226833570568), powerIntervalFromScaled (43/256:ℚ) (212076984204,215894338652)⟩ ![
    ⟨⟨powerIntervalFromScaled (6533850541/6424368000:ℚ) (10369991236678,10371743724396), powerIntervalFromScaled (26147642477/25697472000:ℚ) (10380435964483,10382238830233)⟩,⟨powerIntervalFromScaled (7985790257164651/125000000000000000:ℚ) (177739374561,178795252149), powerIntervalFromScaled (16693791725124781/250000000000000000:ℚ) (189637523957,190745917553)⟩⟩,
    ⟨⟨powerIntervalFromScaled (38477568503/51394944000:ℚ) (5351313586835,5366826173694), powerIntervalFromScaled (154192106327/205579776000:ℚ) (5372501997341,5387977433493)⟩,⟨powerIntervalFromScaled (70414057716414651/125000000000000000:ℚ) (4313391003336,4318724929203), powerIntervalFromScaled (142160732971199781/250000000000000000:ℚ) (4373323193506,4378642429673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16749265469/17131648000:ℚ) (9524116670142,9526266802000), powerIntervalFromScaled (67091005981/68526592000:ℚ) (9552986572907,9555009333727)⟩,⟨powerIntervalFromScaled (18326158963489651/125000000000000000:ℚ) (600246375482,602733130880), powerIntervalFromScaled (37840655888524781/250000000000000000:ℚ) (628972953545,631535327811)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (43/256:ℚ) (212076984204,215894338652), powerIntervalFromScaled (21/128:ℚ) (201567329575,205243800995)⟩ ![
    ⟨⟨powerIntervalFromScaled (26147642477/25697472000:ℚ) (10380435964483,10382238830233), powerIntervalFromScaled (871996093/856582400:ℚ) (10390886316632,10392739636698)⟩,⟨powerIntervalFromScaled (16017461913688153/250000000000000000:ℚ) (178487947967,179547163471), powerIntervalFromScaled (2676634294514273/40000000000000000:ℚ) (190223201686,191334151303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154192106327/205579776000:ℚ) (5372501997341,5387977433493), powerIntervalFromScaled (77236969321/102789888000:ℚ) (5393735380200,5409173199373)⟩,⟨powerIntervalFromScaled (140606622846813153/250000000000000000:ℚ) (4303455226575,4308791469968), powerIntervalFromScaled (22708370163082273/40000000000000000:ℚ) (4362806598631,4368128500246)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67091005981/68526592000:ℚ) (9552986572907,9555009333727), powerIntervalFromScaled (33592475043/34263296000:ℚ) (9581903406839,9583798186448)⟩,⟨powerIntervalFromScaled (36240998169938153/250000000000000000:ℚ) (590403033532,592863416370), powerIntervalFromScaled (5986431860818273/40000000000000000:ℚ) (618639119329,621174518538)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (21/128:ℚ) (201567329575,205243800995), powerIntervalFromScaled (41/256:ℚ) (191343981009,194880940346)⟩ ![
    ⟨⟨powerIntervalFromScaled (871996093/856582400:ℚ) (10390886316632,10392739636698), powerIntervalFromScaled (26172123103/25697472000:ℚ) (10401342293519,10403246144218)⟩,⟨powerIntervalFromScaled (12844049476758969/200000000000000000:ℚ) (179102150039,180164100829), powerIntervalFromScaled (67023698942396079/1000000000000000000:ℚ) (190672521393,191785430130)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77236969321/102789888000:ℚ) (5393735380200,5409173199373), powerIntervalFromScaled (154755770957/205579776000:ℚ) (5415013748553,5430413483526)⟩,⟨powerIntervalFromScaled (112300702690598969/200000000000000000:ℚ) (4293112165075,4298450785184), powerIntervalFromScaled (566738792585596079/1000000000000000000:ℚ) (4351884209352,4357208839831)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33592475043/34263296000:ℚ) (9581903406839,9583798186448), powerIntervalFromScaled (67278894191/68526592000:ℚ) (9610867182447,9612633369886)⟩,⟨powerIntervalFromScaled (28656304963398969/200000000000000000:ℚ) (580390797495,582824107126), powerIntervalFromScaled (147921989921696079/1000000000000000000:ℚ) (608137041591,610644765920)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (41/256:ℚ) (191343981009,194880940346), powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649)⟩ ![
    ⟨⟨powerIntervalFromScaled (26172123103/25697472000:ℚ) (10401342293519,10403246144218), powerIntervalFromScaled (3273045427/3212184000:ℚ) (10411803895540,10413758353220)⟩,⟨powerIntervalFromScaled (32168817958060963/500000000000000000:ℚ) (179582006237,180646091854), powerIntervalFromScaled (67098815854126767/1000000000000000000:ℚ) (190985693225,192099966528)⟩⟩,
    ⟨⟨powerIntervalFromScaled (154755770957/205579776000:ℚ) (5415013748553,5430413483526), powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125)⟩,⟨powerIntervalFromScaled (280271820712810963/500000000000000000:ℚ) (4282364046581,4287705097689), powerIntervalFromScaled (565731670350726767/1000000000000000000:ℚ) (4340558403948,4345885821540)⟩⟩,
    ⟨⟨powerIntervalFromScaled (67278894191/68526592000:ℚ) (9610867182447,9612633369886), powerIntervalFromScaled (8421604787/8565824000:ℚ) (9639877910227,9641514893752)⟩,⟨powerIntervalFromScaled (70780990931460963/500000000000000000:ℚ) (570214283417,572619814754), powerIntervalFromScaled (146146326961326767/1000000000000000000:ℚ) (597471457536,599950802543)⟩⟩]))

private theorem secondLRRLRLRChecked : secondLRRLRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false) true)=true :=
  by decide +kernel

private def secondLRRLRL : SmallRowFastTree := .split secondLRRLRLL secondLRRLRLR

private theorem secondLRRLRLChecked : secondLRRLRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLRLLChecked secondLRRLRLRChecked

private def secondLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (5/32:ℚ) (181405836657,184804718649), powerIntervalFromScaled (19/128:ℚ) (162380638068,165507930114)⟩ ![
    ⟨⟨powerIntervalFromScaled (3273045427/3212184000:ℚ) (10411803895540,10413758353220), powerIntervalFromScaled (13104422021/12848736000:ℚ) (10432743976560,10434799877376)⟩,⟨powerIntervalFromScaled (63369768945070919/1000000000000000000:ℚ) (175637802626,176684284291), powerIntervalFromScaled (17049527067927427/250000000000000000:ℚ) (195587390631,196721627883)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1139982377/1511616000:ℚ) (5436337115521,5451698298125), powerIntervalFromScaled (77800633951/102789888000:ℚ) (5479118897695,5494401567266)⟩,⟨powerIntervalFromScaled (557409599956070919/1000000000000000000:ℚ) (4247330398537,4252679097825), powerIntervalFromScaled (141436196568402427/250000000000000000:ℚ) (4340705841598,4346033223187)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8421604787/8565824000:ℚ) (9639877910227,9641514893752), powerIntervalFromScaled (33780363253/34263296000:ℚ) (9698040264223,9699417001560)⟩,⟨powerIntervalFromScaled (136908056526670919/1000000000000000000:ℚ) (542960302085,545290107795), powerIntervalFromScaled (36347676700752427/250000000000000000:ℚ) (592951005175,595418237649)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/128:ℚ) (162380638068,165507930114), powerIntervalFromScaled (9/64:ℚ) (144482443074,147344677056)⟩ ![
    ⟨⟨powerIntervalFromScaled (13104422021/12848736000:ℚ) (10432743976560,10434799877376), powerIntervalFromScaled (2186110389/2141456000:ℚ) (10453706562846,10455864212577)⟩,⟨powerIntervalFromScaled (31719707485637167/500000000000000000:ℚ) (175920691113,176968439698), powerIntervalFromScaled (34061230860494047/500000000000000000:ℚ) (195269617127,196402480935)⟩⟩,
    ⟨⟨powerIntervalFromScaled (77800633951/102789888000:ℚ) (5479118897695,5494401567266), powerIntervalFromScaled (39041233133/51394944000:ℚ) (5522080831294,5537283103812)⟩,⟨powerIntervalFromScaled (277648762923887167/500000000000000000:ℚ) (4223772327474,4229125931161), powerIntervalFromScaled (281742484803744047/500000000000000000:ℚ) (4315326450939,4320659921445)⟩⟩,
    ⟨⟨powerIntervalFromScaled (33780363253/34263296000:ℚ) (9698040264223,9699417001560), powerIntervalFromScaled (16937153679/17131648000:ℚ) (9756390552550,9757504587338)⟩,⟨powerIntervalFromScaled (66637688747587167/500000000000000000:ℚ) (521983603812,524253757105), powerIntervalFromScaled (70796416477344047/500000000000000000:ℚ) (570396360840,572802391522)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (9/64:ℚ) (144482443074,147344677056), powerIntervalFromScaled (17/128:ℚ) (127701540329,130305799802)⟩ ![
    ⟨⟨powerIntervalFromScaled (2186110389/2141456000:ℚ) (10453706562846,10455864212577), powerIntervalFromScaled (772288391/755808000:ℚ) (10474691657550,10476951362229)⟩,⟨powerIntervalFromScaled (1980592246567873/31250000000000000:ℚ) (175675093674,176721742386), powerIntervalFromScaled (67918568714038999/1000000000000000000:ℚ) (194413927621,195543089267)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39041233133/51394944000:ℚ) (5522080831294,5537283103812), powerIntervalFromScaled (78364298581/102789888000:ℚ) (5565223020578,5580343004480)⟩,⟨powerIntervalFromScaled (8641246682266749/15625000000000000:ℚ) (4198635567466,4203994191264), powerIntervalFromScaled (561081141869238999/1000000000000000000:ℚ) (4288381626877,4293721321813)⟩⟩,
    ⟨⟨powerIntervalFromScaled (16937153679/17131648000:ℚ) (9756390552550,9757504587338), powerIntervalFromScaled (1998132439/2015488000:ℚ) (9814928858734,9815777728366)⟩,⟨powerIntervalFromScaled (1011689963097437/7812500000000000:ℚ) (500442150090,502649750981), powerIntervalFromScaled (137650169743638999/1000000000000000000:ℚ) (547277758145,549619691837)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (17/128:ℚ) (127701540329,130305799802), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (772288391/755808000:ℚ) (10474691657550,10476951362229), powerIntervalFromScaled (164264287/160609200:ℚ) (10495699263821,10498061329739)⟩,⟨powerIntervalFromScaled (31594706144114131/500000000000000000:ℚ) (174905901444,175949102158), powerIntervalFromScaled (54070061185893/800000000000000:ℚ) (193027376673,194150527559)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78364298581/102789888000:ℚ) (5565223020578,5580343004480), powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690)⟩,⟨powerIntervalFromScaled (275318704346564131/500000000000000000:ℚ) (4171940801433,4177304514342), powerIntervalFromScaled (446827552143653/800000000000000:ℚ) (4259893828582,4265239833804)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1998132439/2015488000:ℚ) (9814928858734,9815777728366), powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744)⟩,⟨powerIntervalFromScaled (62785947543864131/500000000000000000:ℚ) (478379606388,480521723994), powerIntervalFromScaled (106851085091173/800000000000000:ℚ) (523639798991,525914706620)⟩⟩]))

private theorem secondLRRLRRChecked : secondLRRLRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondLRRLR : SmallRowFastTree := .split secondLRRLRL secondLRRLRR

private theorem secondLRRLRChecked : secondLRRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondLRRLRLChecked secondLRRLRRChecked

private def secondLRRL : SmallRowFastTree := .split secondLRRLL secondLRRLR

private theorem secondLRRLChecked : secondLRRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) false)=true :=
  SmallRowFastTree.check_split secondLRRLLChecked secondLRRLRChecked

private def secondLRRRL : SmallRowFastTree := .split (.split (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (15/128:ℚ) (97450390807,99562265955)⟩ ![
    ⟨⟨powerIntervalFromScaled (164264287/160609200:ℚ) (10495699263821,10498061329739), powerIntervalFromScaled (4384461091/4282912000:ℚ) (10516729384806,10519194118507)⟩,⟨powerIntervalFromScaled (62871878786183307/1000000000000000000:ℚ) (173619686617,174657110546), powerIntervalFromScaled (67130690496985417/1000000000000000000:ℚ) (191118631908,192233484227)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/6424368000:ℚ) (5608545569487,5623581365690), powerIntervalFromScaled (78927963211/102789888000:ℚ) (5652048581650,5666998283570)⟩,⟨powerIntervalFromScaled (548091462279883307/1000000000000000000:ℚ) (4143709808173,4149078629945), powerIntervalFromScaled (555846059930385417/1000000000000000000:ℚ) (4229886676313,4235239025603)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2128887223/2141456000:ℚ) (9873655266108,9874236501744), powerIntervalFromScaled (34156139673/34263296000:ℚ) (9932569857810,9932880984391)⟩,⟨powerIntervalFromScaled (121503192197783307/1000000000000000000:ℚ) (455842191470,457915866538), powerIntervalFromScaled (129335090268285417/1000000000000000000:ℚ) (499529561193,501734482323)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/128:ℚ) (97450390807,99562265955), powerIntervalFromScaled (7/64:ℚ) (83958181354,85836863886)⟩ ![
    ⟨⟨powerIntervalFromScaled (4384461091/4282912000:ℚ) (10516729384806,10519194118507), powerIntervalFromScaled (6582811793/6424368000:ℚ) (10537782023651,10540349731936)⟩,⟨powerIntervalFromScaled (12485497927384121/200000000000000000:ℚ) (171824693851,172854032381), powerIntervalFromScaled (33274590683145387/500000000000000000:ℚ) (188697973995,189802261617)⟩⟩,
    ⟨⟨powerIntervalFromScaled (78927963211/102789888000:ℚ) (5652048581650,5666998283570), powerIntervalFromScaled (39604897763/51394944000:ℚ) (5695732160384,5710593853953)⟩,⟨powerIntervalFromScaled (109080615487044121/200000000000000000:ℚ) (4113965510872,4119339409562), powerIntervalFromScaled (276508630840945387/500000000000000000:ℚ) (4198385012198,4203743684924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (34156139673/34263296000:ℚ) (9932569857810,9932880984391), powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991672716788,9991711253046)⟩,⟨powerIntervalFromScaled (23458267505184121/200000000000000000:ℚ) (432878858211,434881106490), powerIntervalFromScaled (62482567032945387/500000000000000000:ℚ) (474996767951,477128714102)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (7/64:ℚ) (83958181354,85836863886), powerIntervalFromScaled (3/32:ℚ) (60180800052,61622348287)⟩ ![
    ⟨⟨powerIntervalFromScaled (6582811793/6424368000:ℚ) (10537782023651,10540349731936), powerIntervalFromScaled (1099175351/1070728000:ℚ) (10579954867481,10582729446355)⟩,⟨powerIntervalFromScaled (29868659030469833/500000000000000000:ℚ) (161085957904,162066336040), powerIntervalFromScaled (16781317248459003/250000000000000000:ℚ) (191096018524,192210772360)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39604897763/51394944000:ℚ) (5695732160384,5710593853953), powerIntervalFromScaled (19943365039/25697472000:ℚ) (5783641429282,5798321334119)⟩,⟨powerIntervalFromScaled (269089064642269833/500000000000000000:ℚ) (4034366675950,4039752600203), powerIntervalFromScaled (137832563830134003/250000000000000000:ℚ) (4179634030460,4184996302399)⟩⟩,
    ⟨⟨powerIntervalFromScaled (17125041889/17131648000:ℚ) (9991672716788,9991711253046), powerIntervalFromScaled (8609492997/8565824000:ℚ) (10109929454434,10110443567400)⟩,⟨powerIntervalFromScaled (53482952978219833/500000000000000000:ℚ) (378208769157,380033547556), powerIntervalFromScaled (30434049920034003/250000000000000000:ℚ) (457123525527,459201135094)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (3/32:ℚ) (60180800052,61622348287), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (1099175351/1070728000:ℚ) (10579954867481,10582729446355), powerIntervalFromScaled (1654883183/1606092000:ℚ) (10664570907529,10667762920401)⟩,⟨powerIntervalFromScaled (53964617365923297/1000000000000000000:ℚ) (138800939374,139676252757), powerIntervalFromScaled (3343387132290293/50000000000000000:ℚ) (190022841312,191132916814)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/25697472000:ℚ) (5783641429282,5798321334119), powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201)⟩,⟨powerIntervalFromScaled (523148478485923297/1000000000000000000:ℚ) (3870373326445,3875776698538), powerIntervalFromScaled (27324954323285293/50000000000000000:ℚ) (4126083543838,4131455412175)⟩⟩,
    ⟨⟨powerIntervalFromScaled (8609492997/8565824000:ℚ) (10109929454434,10110443567400), powerIntervalFromScaled (4351718551/4282912000:ℚ) (10348598646025,10350248104439)⟩,⟨powerIntervalFromScaled (85716098962123297/1000000000000000000:ℚ) (273408712606,274858899858), powerIntervalFromScaled (5693514197525293/50000000000000000:ℚ) (414506668308,416450481222)⟩⟩])

private theorem secondLRRRLChecked : secondLRRRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true) false)=true :=
  by decide +kernel

private def secondLRRRR : SmallRowFastTree := .leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (0:ℚ) (0,2)⟩ ![
    ⟨⟨powerIntervalFromScaled (1654883183/1606092000:ℚ) (10664570907529,10667762920401), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (10222769345597551/250000000000000000:ℚ) (92443076870,93081633185), powerIntervalFromScaled (30616454623662769/500000000000000000:ℚ) (167028976958,168036576976)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/12848736000:ℚ) (5961631277756,5975924309201), powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792)⟩,⟨powerIntervalFromScaled (122702356018872551/250000000000000000:ℚ) (3524937718918,3530343875733), powerIntervalFromScaled (265763436112312769/500000000000000000:ℚ) (3961526270560,3966921178068)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4351718551/4282912000:ℚ) (10348598646025,10350248104439), powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723)⟩,⟨powerIntervalFromScaled (10222769345597551/250000000000000000:ℚ) (92443076870,93081633185), powerIntervalFromScaled (46415067698862769/500000000000000000:ℚ) (307287097458,308863947106)⟩⟩]

private theorem secondLRRRRChecked : secondLRRRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true) true)=true :=
  by decide +kernel

private def secondLRRR : SmallRowFastTree := .split secondLRRRL secondLRRRR

private theorem secondLRRRChecked : secondLRRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true) true)=true :=
  SmallRowFastTree.check_split secondLRRRLChecked secondLRRRRChecked

private def secondLRR : SmallRowFastTree := .split secondLRRL secondLRRR

private theorem secondLRRChecked : secondLRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true) true)=true :=
  SmallRowFastTree.check_split secondLRRLChecked secondLRRRChecked

private def secondLR : SmallRowFastTree := .split secondLRL secondLRR

private theorem secondLRChecked : secondLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot false) true)=true :=
  SmallRowFastTree.check_split secondLRLChecked secondLRRChecked

private def secondL : SmallRowFastTree := .split secondLL secondLR

private theorem secondLChecked : secondL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf smallRowRayRoot false)=true :=
  SmallRowFastTree.check_split secondLLChecked secondLRChecked

private def secondRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884)⟩ ![
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (1679363809/1606092000:ℚ) (11006643429655,11011554713903)⟩,⟨powerIntervalFromScaled (265345286097/10000000000000:ℚ) (49056932566,49441816852), powerIntervalFromScaled (11776933045077449/250000000000000000:ℚ) (113743287769,114494079384)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/803046000:ℚ) (6326318885677,6339743339792), powerIntervalFromScaled (10676263307/12848736000:ℚ) (6702659537392,6715085878684)⟩,⟨powerIntervalFromScaled (1140453530329/2500000000000:ℚ) (3166627122527,3171983443149), powerIntervalFromScaled (124491088344402449/250000000000000000:ℚ) (3600478601299,3605888238504)⟩⟩,
    ⟨⟨powerIntervalFromScaled (519/500:ℚ) (10834885097650,10838926806723), powerIntervalFromScaled (4539606761/4282912000:ℚ) (11333134122437,11339732747237)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (11776933045077449/250000000000000000:ℚ) (113743287769,114494079384)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (1/16:ℚ) (25066912060,25771638884), powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997)⟩ ![
    ⟨⟨powerIntervalFromScaled (1679363809/1606092000:ℚ) (11006643429655,11011554713903), powerIntervalFromScaled (845802061/803046000:ℚ) (11179847489086,11185648356527)⟩,⟨powerIntervalFromScaled (597596747669707/50000000000000000:ℚ) (15248370644,15394419721), powerIntervalFromScaled (39924366397616693/1000000000000000000:ℚ) (89258805574,89879996674)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/12848736000:ℚ) (6702659537392,6715085878684), powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261)⟩,⟨powerIntervalFromScaled (21015847198999707/50000000000000000:ℚ) (2808641994990,2813888879132), powerIntervalFromScaled (470322755623916693/1000000000000000000:ℚ) (3311479221919,3316862508303)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4539606761/4282912000:ℚ) (11333134122437,11339732747237), powerIntervalFromScaled (2316775433/2141456000:ℚ) (11843383304850,11852706572140)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (2737694330395293/50000000000000000:ℚ) (141785300860,142674973479)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (1/8:ℚ) (112027753750,114381694997), powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822)⟩ ![
    ⟨⟨powerIntervalFromScaled (845802061/803046000:ℚ) (11179847489086,11185648356527), powerIntervalFromScaled (113589629/107072800:ℚ) (11354498851693,11361209438720)⟩,⟨powerIntervalFromScaled (3361851112507/800000000000000:ℚ) (3297116535,3336196929), powerIntervalFromScaled (20273623108920559/500000000000000000:ℚ) (91306465973,91938842752)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/6424368000:ℚ) (7090703224917,7101998266261), powerIntervalFromScaled (11239927937/12848736000:ℚ) (7490498843515,7500525814300)⟩,⟨powerIntervalFromScaled (312216541066107/800000000000000:ℚ) (2519437323042,2524547096580), powerIntervalFromScaled (224730836317370559/500000000000000000:ℚ) (3098520456176,3103860757809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2316775433/2141456000:ℚ) (11843383304850,11852706572140), powerIntervalFromScaled (4727494971/4282912000:ℚ) (12365669573867,12377888226975)⟩,⟨powerIntervalFromScaled (12903167679279441/500000000000000000:ℚ) (47097125375,47469477954), powerIntervalFromScaled (77972451947893/800000000000000:ℚ) (330026975237,331685710596)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (3/16:ℚ) (268956935432,273497105822), powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724)⟩ ![
    ⟨⟨powerIntervalFromScaled (113589629/107072800:ℚ) (11354498851693,11361209438720), powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277)⟩,⟨powerIntervalFromScaled (524504903003901/125000000000000000:ℚ) (3289906163,3328911804), powerIntervalFromScaled (12372042845946939/250000000000000000:ℚ) (122262355497,123056316149)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11239927937/12848736000:ℚ) (7490498843515,7500525814300), powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405)⟩,⟨powerIntervalFromScaled (45868589901403901/125000000000000000:ℚ) (2301951922061,2306926676456), powerIntervalFromScaled (108972043050396939/250000000000000000:ℚ) (2962392270269,2967693908628)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4727494971/4282912000:ℚ) (12365669573867,12377888226975), powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590)⟩,⟨powerIntervalFromScaled (12907225208403061/250000000000000000:ℚ) (130088349708,130921192608), powerIntervalFromScaled (16688961700908599/125000000000000000:ℚ) (523340202393,525614250562)⟩⟩]))

private theorem secondRLLChecked : secondRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) false)=true :=
  by decide +kernel

private def secondRLRLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (1/4:ℚ) (500668673492,507657747724), powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125)⟩ ![
    ⟨⟨powerIntervalFromScaled (429021187/401523000:ℚ) (11530599083563,11538239654277), powerIntervalFromScaled (1148136603/1070728000:ℚ) (11619193012264,11627306213589)⟩,⟨powerIntervalFromScaled (5354821070529837/250000000000000000:ℚ) (35845543241,36143438867), powerIntervalFromScaled (387009007712913/8000000000000000:ℚ) (118258289152,119032072924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/3212184000:ℚ) (7902094243073,7910712854405), powerIntervalFromScaled (23325352819/25697472000:ℚ) (8112331539775,8120192280734)⟩,⟨powerIntervalFromScaled (93032669391904837/250000000000000000:ℚ) (2349735346073,2354742260758), powerIntervalFromScaled (3289812880104913/8000000000000000:ℚ) (2720095160662,2725304936886)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1205359769/1070728000:ℚ) (12900029227359,12915316982590), powerIntervalFromScaled (9736822257/8565824000:ℚ) (13171747749490,13188636116894)⟩,⟨powerIntervalFromScaled (708535107323887/8000000000000000:ℚ) (286833697764,288334778319), powerIntervalFromScaled (33678426512095163/250000000000000000:ℚ) (530257759356,532551587927)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (9/32:ℚ) (645713501302,653956622125), powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424)⟩ ![
    ⟨⟨powerIntervalFromScaled (1148136603/1070728000:ℚ) (11619193012264,11627306213589), powerIntervalFromScaled (1728325061/1606092000:ℚ) (11708149741251,11716740686805)⟩,⟨powerIntervalFromScaled (14416198573912619/500000000000000000:ℚ) (55404650197,55829351197), powerIntervalFromScaled (7283186234329757/125000000000000000:ℚ) (155304538498,156258124343)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23325352819/25697472000:ℚ) (8112331539775,8120192280734), powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017)⟩,⟨powerIntervalFromScaled (183623093763312619/500000000000000000:ℚ) (2304686469966,2309663103896), powerIntervalFromScaled (51118954640442257/125000000000000000:ℚ) (2698076466787,2703276362769)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9736822257/8565824000:ℚ) (13171747749490,13188636116894), powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613)⟩,⟨powerIntervalFromScaled (12123747980995243/125000000000000000:ℚ) (327670291132,329320650298), powerIntervalFromScaled (72998340066487381/500000000000000000:ℚ) (596575339084,599052286964)⟩⟩])

private theorem secondRLRLLChecked : secondRLRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) false)=true :=
  by decide +kernel

private def secondRLRLRL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/16:ℚ) (810729632275,820214696424), powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658)⟩ ![
    ⟨⟨powerIntervalFromScaled (1728325061/1606092000:ℚ) (11708149741251,11716740686805), powerIntervalFromScaled (2308513519/2141456000:ℚ) (11752764216217,11761595956426)⟩,⟨powerIntervalFromScaled (1718222970376779/40000000000000000:ℚ) (99360703847,100036433614), powerIntervalFromScaled (29799790471894501/500000000000000000:ℚ) (160542079250,161519950170)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11803592567/12848736000:ℚ) (8325536275848,8332602783017), powerIntervalFromScaled (47496202583/51394944000:ℚ) (8433253219621,8439908841398)⟩,⟨powerIntervalFromScaled (15004971430488779/40000000000000000:ℚ) (2377481391650,2382506322882), powerIntervalFromScaled (198930463742044501/500000000000000000:ℚ) (2591551227570,2596699552398)⟩⟩,
    ⟨⟨powerIntervalFromScaled (4915383181/4282912000:ℚ) (13446497955107,13465031459613), powerIntervalFromScaled (19755476829/17131648000:ℚ) (13585011306165,13604384188668)⟩,⟨powerIntervalFromScaled (57117620220905499/500000000000000000:ℚ) (416454528141,418404592490), powerIntervalFromScaled (5652929958591221/40000000000000000:ℚ) (568805950238,571207616345)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (21/64:ℚ) (900834339164,910929023658), powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563)⟩ ![
    ⟨⟨powerIntervalFromScaled (2308513519/2141456000:ℚ) (11752764216217,11761595956426), powerIntervalFromScaled (693778087/642436800:ℚ) (11797469463623,11806543282805)⟩,⟨powerIntervalFromScaled (12155464828171279/250000000000000000:ℚ) (119139437374,119917678290), powerIntervalFromScaled (65943816554768947/1000000000000000000:ℚ) (186188442909,187281729554)⟩⟩,
    ⟨⟨powerIntervalFromScaled (47496202583/51394944000:ℚ) (8433253219621,8439908841398), powerIntervalFromScaled (23889017449/25697472000:ℚ) (8541714159238,8547949646562)⟩,⟨powerIntervalFromScaled (93620305734246279/250000000000000000:ℚ) (2371512492834,2376533588631), powerIntervalFromScaled (397894916214368947/1000000000000000000:ℚ) (2591875600176,2597024091682)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19755476829/17131648000:ℚ) (13585011306165,13604384188668), powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523)⟩,⟨powerIntervalFromScaled (117280892440031053/1000000000000000000:ℚ) (432822380700,434824451131), powerIntervalFromScaled (36293646614778721/250000000000000000:ℚ) (591660084051,594123848202)⟩⟩])

private theorem secondRLRLRLChecked : secondRLRLRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (11/32:ℚ) (996057125811,1006750420563), powerIntervalFromScaled (45/128:ℚ) (1045599809180,1056587503482)⟩ ![
    ⟨⟨powerIntervalFromScaled (693778087/642436800:ℚ) (11797469463623,11806543282805), powerIntervalFromScaled (4629267351/4282912000:ℚ) (11819856134506,11829051475409)⟩,⟨powerIntervalFromScaled (57109218479680659/1000000000000000000:ℚ) (150809964912,151742502981), powerIntervalFromScaled (33546684908930829/500000000000000000:ℚ) (190962982531,192077156903)⟩⟩,
    ⟨⟨powerIntervalFromScaled (23889017449/25697472000:ℚ) (8541714159238,8547949646562), powerIntervalFromScaled (95837902111/102789888000:ℚ) (8596223847813,8602245783171)⟩,⟨powerIntervalFromScaled (379789787703480659/1000000000000000000:ℚ) (2420928810300,2425980998949), powerIntervalFromScaled (196334450128180829/500000000000000000:ℚ) (2542152649459,2547274889779)⟩⟩,
    ⟨⟨powerIntervalFromScaled (9924710467/8565824000:ℚ) (13724284213984,13744507740523), powerIntervalFromScaled (39792785973/34263296000:ℚ) (13794205670734,13814858758003)⟩,⟨powerIntervalFromScaled (62794052609119171/500000000000000000:ℚ) (478470086234,480612475407), powerIntervalFromScaled (141471509779719341/1000000000000000000:ℚ) (569680440381,572084507167)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (45/128:ℚ) (1045599809180,1056587503482), powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929)⟩ ![
    ⟨⟨powerIntervalFromScaled (4629267351/4282912000:ℚ) (11819856134506,11829051475409), powerIntervalFromScaled (6950021183/6424368000:ℚ) (11842265507513,11851582691955)⟩,⟨powerIntervalFromScaled (3022148784295971/50000000000000000:ℚ) (163881506399,164874729100), powerIntervalFromScaled (70620261034933401/1000000000000000000:ℚ) (205848452375,207026635983)⟩⟩,
    ⟨⟨powerIntervalFromScaled (95837902111/102789888000:ℚ) (8596223847813,8602245783171), powerIntervalFromScaled (48059867213/51394944000:ℚ) (8650919799302,8656725850844)⟩,⟨powerIntervalFromScaled (18996432989850971/50000000000000000:ℚ) (2422225878284,2427278862937), powerIntervalFromScaled (392983489704233401/1000000000000000000:ℚ) (2545137154117,2550261010171)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39792785973/34263296000:ℚ) (13794205670734,13814858758003), powerIntervalFromScaled (19943365039/17131648000:ℚ) (13864317219267,13885402700495)⟩,⟨powerIntervalFromScaled (126814692587866599/1000000000000000000:ℚ) (485332240359,487495152568), powerIntervalFromScaled (7146951258404029/50000000000000000:ℚ) (578359278205,580787063661)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (23/64:ℚ) (1096436240891,1107714659929), powerIntervalFromScaled (47/128:ℚ) (1148570978888,1160136150376)⟩ ![
    ⟨⟨powerIntervalFromScaled (6950021183/6424368000:ℚ) (11842265507513,11851582691955), powerIntervalFromScaled (13912282679/12848736000:ℚ) (11864697585645,11874136935687)⟩,⟨powerIntervalFromScaled (63920324880337179/1000000000000000000:ℚ) (177877991587,178934487624), powerIntervalFromScaled (9286355348806393/125000000000000000:ℚ) (221711850229,222956500689)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48059867213/51394944000:ℚ) (8650919799302,8656725850844), powerIntervalFromScaled (96401566741/102789888000:ℚ) (8705802101237,8711389930615)⟩,⟨powerIntervalFromScaled (380195025387537179/1000000000000000000:ℚ) (2424714355072,2429768864034), powerIntervalFromScaled (49178176701443893/125000000000000000:ℚ) (2549331555768,2554457673867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (19943365039/17131648000:ℚ) (13864317219267,13885402700495), powerIntervalFromScaled (39980674183/34263296000:ℚ) (13934618926833,13956139640802)⟩,⟨powerIntervalFromScaled (15989291048118607/125000000000000000:ℚ) (491510470526,493691737906), powerIntervalFromScaled (144279945631162821/1000000000000000000:ℚ) (586325765565,588775153864)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (47/128:ℚ) (1148570978888,1160136150376), powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271)⟩ ![
    ⟨⟨powerIntervalFromScaled (13912282679/12848736000:ℚ) (11864697585645,11874136935687), powerIntervalFromScaled (290094229/267682000:ℚ) (11887152371900,11896714209850)⟩,⟨powerIntervalFromScaled (8442722466652609/125000000000000000:ℚ) (192835778957,193958098104), powerIntervalFromScaled (78105586434793399/1000000000000000000:ℚ) (238589053874,239902581052)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96401566741/102789888000:ℚ) (8705802101237,8711389930615), powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315)⟩,⟨powerIntervalFromScaled (47573673798340109/125000000000000000:ℚ) (2428400134500,2433456894273), powerIntervalFromScaled (393995134875593399/1000000000000000000:ℚ) (2554742145813,2559871166862)⟩⟩,
    ⟨⟨powerIntervalFromScaled (39980674183/34263296000:ℚ) (13934618926833,13956139640802), powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582)⟩,⟨powerIntervalFromScaled (128886547684006601/1000000000000000000:ℚ) (496993440195,499190901243), powerIntervalFromScaled (18186720554997391/125000000000000000:ℚ) (593566899230,596035784969)⟩⟩]))

private theorem secondRLRLRRChecked : secondRLRLRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRLR : SmallRowFastTree := .split secondRLRLRL secondRLRLRR

private theorem secondRLRLRChecked : secondRLRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLRLChecked secondRLRLRRChecked

private def secondRLRL : SmallRowFastTree := .split secondRLRLL secondRLRLR

private theorem secondRLRLChecked : secondRLRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) false)=true :=
  SmallRowFastTree.check_split secondRLRLLChecked secondRLRLRChecked

private def secondRLRRLLL : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (3/8:ℚ) (1202008498620,1213856157271), powerIntervalFromScaled (49/128:ℚ) (1256753196240,1268878788084)⟩ ![
    ⟨⟨powerIntervalFromScaled (290094229/267682000:ℚ) (11887152371900,11896714209850), powerIntervalFromScaled (2787352661/2569747200:ℚ) (11909629869273,11919314517684)⟩,⟨powerIntervalFromScaled (3565392230623939/50000000000000000:ℚ) (208791494154,209982141284), powerIntervalFromScaled (20516238715861149/250000000000000000:ℚ) (256516213755,257900974192)⟩⟩,
    ⟨⟨powerIntervalFromScaled (355453673/377904000:ℚ) (8760870840934,8766238103315), powerIntervalFromScaled (96965231371/102789888000:ℚ) (8816126105494,8821270449573)⟩,⟨powerIntervalFromScaled (19055612571178939/50000000000000000:ℚ) (2433289591628,2438349324574), powerIntervalFromScaled (98673276990011149/250000000000000000:ℚ) (2561375692828,2566508249992)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2504663643/2141456000:ℚ) (14005110860545,14027069651582), powerIntervalFromScaled (40168562393/34263296000:ℚ) (14075793087386,14098192805349)⟩,⟨powerIntervalFromScaled (32432723500263851/250000000000000000:ℚ) (501770890195,503982388465), powerIntervalFromScaled (7328999207701061/50000000000000000:ℚ) (600070703246,602556990075)⟩⟩]) (.split (.leaf ⟨powerIntervalFromScaled (49/128:ℚ) (1256753196240,1268878788084), powerIntervalFromScaled (99/256:ℚ) (1284617089618,1296879851251)⟩ ![
    ⟨⟨powerIntervalFromScaled (2787352661/2569747200:ℚ) (11909629869273,11919314517684), powerIntervalFromScaled (9295255641/8565824000:ℚ) (11920877135564,11930623310239)⟩,⟨powerIntervalFromScaled (954380877036107/12500000000000000:ℚ) (230775264809,232057130413), powerIntervalFromScaled (82974857018424019/1000000000000000000:ℚ) (260693940837,262095030867)⟩⟩,
    ⟨⟨powerIntervalFromScaled (96965231371/102789888000:ℚ) (8816126105494,8821270449573), powerIntervalFromScaled (194212295057/205579776000:ℚ) (8843823711760,8848855712928)⟩,⟨powerIntervalFromScaled (4806590373674857/12500000000000000:ℚ) (2465300911244,2470379753945), powerIntervalFromScaled (392325233396324019/1000000000000000000:ℚ) (2538893558735,2544014028781)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40168562393/34263296000:ℚ) (14075793087386,14098192805349), powerIntervalFromScaled (80431068891/68526592000:ℚ) (14111205581623,14133826833475)⟩,⟨powerIntervalFromScaled (133641464792875981/1000000000000000000:ℚ) (524085643436,526361829602), powerIntervalFromScaled (1799623527008893/12500000000000000:ℚ) (584480586498,586924985472)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (99/256:ℚ) (1284617089618,1296879851251), powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172)⟩ ![
    ⟨⟨powerIntervalFromScaled (9295255641/8565824000:ℚ) (11920877135564,11930623310239), powerIntervalFromScaled (6974501809/6424368000:ℚ) (11932130080758,11941937862427)⟩,⟨powerIntervalFromScaled (39180599168216121/500000000000000000:ℚ) (239733912333,241052046474), powerIntervalFromScaled (21261169052744567/250000000000000000:ℚ) (270276688221,271714863959)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194212295057/205579776000:ℚ) (8843823711760,8848855712928), powerIntervalFromScaled (48623531843/51394944000:ℚ) (8871567981808,8876487049820)⟩,⟨powerIntervalFromScaled (192453139798566121/500000000000000000:ℚ) (2468862228161,2473943158926), powerIntervalFromScaled (98187504647844567/250000000000000000:ℚ) (2542922111331,2548044768710)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80431068891/68526592000:ℚ) (14111205581623,14133826833475), powerIntervalFromScaled (20131253249/17131648000:ℚ) (14146665674200,14169509174476)⟩,⟨powerIntervalFromScaled (33497042098730433/250000000000000000:ℚ) (526078854561,528360749784), powerIntervalFromScaled (72197966434233879/500000000000000000:ℚ) (587016476738,589467730503)⟩⟩]))

private theorem secondRLRRLLLChecked : secondRLRRLLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) false)=true :=
  by decide +kernel

private def secondRLRRLLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (25/64:ℚ) (1312809391618,1325208078172), powerIntervalFromScaled (101/256:ℚ) (1341330630771,1353863962442)⟩ ![
    ⟨⟨powerIntervalFromScaled (6974501809/6424368000:ℚ) (11932130080758,11941937862427), powerIntervalFromScaled (27910247549/25697472000:ℚ) (11943388705227,11953258174650)⟩,⟨powerIntervalFromScaled (40204192409185121/500000000000000000:ℚ) (248965500379,250320491300), powerIntervalFromScaled (43575438552410949/500000000000000000:ℚ) (280139860179,281615683461)⟩⟩,
    ⟨⟨powerIntervalFromScaled (48623531843/51394944000:ℚ) (8871567981808,8876487049820), powerIntervalFromScaled (194775959687/205579776000:ℚ) (8899358926468,8904164470269)⟩,⟨powerIntervalFromScaled (192658877628235121/500000000000000000:ℚ) (2472730046240,2477813236218), powerIntervalFromScaled (196603543499910949/500000000000000000:ℚ) (2547259093543,2552384095231)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20131253249/17131648000:ℚ) (14146665674200,14169509174476), powerIntervalFromScaled (80618957101/68526592000:ℚ) (14182173373452,14205239837377)⟩,⟨powerIntervalFromScaled (67151341119689051/500000000000000000:ℚ) (527889082109,530176152632), powerIntervalFromScaled (72394890727164879/500000000000000000:ℚ) (589363794980,591821379416)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (101/256:ℚ) (1341330630771,1353863962442), powerIntervalFromScaled (51/128:ℚ) (1370181331186,1382847993479)⟩ ![
    ⟨⟨powerIntervalFromScaled (27910247549/25697472000:ℚ) (11943388705227,11953258174650), powerIntervalFromScaled (273749881/251936000:ℚ) (11954653009346,11964584247315)⟩,⟨powerIntervalFromScaled (82492089169914899/1000000000000000000:ℚ) (258474690917,259867118907), powerIntervalFromScaled (89293514853933351/1000000000000000000:ℚ) (290288066539,291802090666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (194775959687/205579776000:ℚ) (8899358926468,8904164470269), powerIntervalFromScaled (97528896001/102789888000:ℚ) (8927196556553,8931887984287)⟩,⟨powerIntervalFromScaled (385761715472714899/1000000000000000000:ℚ) (2476905370059,2481990988880), powerIntervalFromScaled (393696492729833351/1000000000000000000:ℚ) (2551905514895,2557033016106)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80618957101/68526592000:ℚ) (14182173373452,14205239837377), powerIntervalFromScaled (2373908859/2015488000:ℚ) (14217728687704,14241018831194)⟩,⟨powerIntervalFromScaled (134584951968566649/1000000000000000000:ℚ) (529515404106,531807116353), powerIntervalFromScaled (145151369217985101/1000000000000000000:ℚ) (591521456923,593984848377)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (51/128:ℚ) (1370181331186,1382847993479), powerIntervalFromScaled (103/256:ℚ) (1399362012632,1412160656596)⟩ ![
    ⟨⟨powerIntervalFromScaled (273749881/251936000:ℚ) (11954653009346,11964584247315), powerIntervalFromScaled (1117389127/1027898880:ℚ) (11965922993487,11975916080824)⟩,⟨powerIntervalFromScaled (42306185227057017/500000000000000000:ℚ) (268266158977,269696596026), powerIntervalFromScaled (22868161037268581/250000000000000000:ℚ) (300725929924,302278699332)⟩⟩,
    ⟨⟨powerIntervalFromScaled (97528896001/102789888000:ℚ) (8927196556553,8931887984287), powerIntervalFromScaled (195339624317/205579776000:ℚ) (8955080882865,8959657601872)⟩,⟨powerIntervalFromScaled (193119109174657017/500000000000000000:ℚ) (2481389236024,2486477451646), powerIntervalFromScaled (98554572357093581/250000000000000000:ℚ) (2556862416231,2561992570274)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2373908859/2015488000:ℚ) (14217728687704,14241018831194), powerIntervalFromScaled (80806845311/68526592000:ℚ) (14253331625276,14276846164932)⟩,⟨powerIntervalFromScaled (33708730921681419/250000000000000000:ℚ) (530956963537,533252784017), powerIntervalFromScaled (72740318978342983/500000000000000000:ℚ) (593488441333,595957116517)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (103/256:ℚ) (1399362012632,1412160656596), powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082)⟩ ![
    ⟨⟨powerIntervalFromScaled (1117389127/1027898880:ℚ) (11965922993487,11975916080824), powerIntervalFromScaled (3493371061/3212184000:ℚ) (11977198658026,11987253675583)⟩,⟨powerIntervalFromScaled (10846160905524751/125000000000000000:ℚ) (278344592254,279813601711), powerIntervalFromScaled (46844159613762029/500000000000000000:ℚ) (311458085353,313050135281)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195339624317/205579776000:ℚ) (8955080882865,8959657601872), powerIntervalFromScaled (24452682079/25697472000:ℚ) (8983011916193,8987473333010)⟩,⟨powerIntervalFromScaled (48343415187687251/125000000000000000:ℚ) (2486182712542,2491273691096), powerIntervalFromScaled (197386265144862029/500000000000000000:ℚ) (2562130869871,2567263827991)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80806845311/68526592000:ℚ) (14253331625276,14276846164932), powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590)⟩,⟨powerIntervalFromScaled (67526271975687971/500000000000000000:ℚ) (532212968303,534512363509), powerIntervalFromScaled (18222191244562749/125000000000000000:ℚ) (595263789958,597737225850)⟩⟩]))

private theorem secondRLRRLLRChecked : secondRLRRLLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false) true)=true :=
  by decide +kernel

private def secondRLRRLL : SmallRowFastTree := .split secondRLRRLLL secondRLRRLLR

private theorem secondRLRRLLChecked : secondRLRRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLLChecked secondRLRRLLRChecked

private def secondRLRRLRL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (13/32:ℚ) (1428873190615,1441802433082), powerIntervalFromScaled (105/256:ℚ) (1458715376453,1471773800269)⟩ ![
    ⟨⟨powerIntervalFromScaled (3493371061/3212184000:ℚ) (11977198658026,11987253675583), powerIntervalFromScaled (9319736267/8565824000:ℚ) (11988480003334,11998597031993)⟩,⟨powerIntervalFromScaled (17792579526632587/200000000000000000:ℚ) (288714690747,290222826975), powerIntervalFromScaled (95940593879934861/1000000000000000000:ℚ) (322489179854,324121036015)⟩⟩,
    ⟨⟨powerIntervalFromScaled (24452682079/25697472000:ℚ) (8983011916193,8987473333010), powerIntervalFromScaled (195903288947/205579776000:ℚ) (9010989667314,9015335187674)⟩,⟨powerIntervalFromScaled (77457816413012587/200000000000000000:ℚ) (2491286900185,2496380805822), powerIntervalFromScaled (395359268063234861/1000000000000000000:ℚ) (2567711979736,2572847890963)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10112598677/8565824000:ℚ) (14288982194478,14312721847590), powerIntervalFromScaled (80994733521/68526592000:ℚ) (14324680403613,14348645888157)⟩,⟨powerIntervalFromScaled (135237759765265139/1000000000000000000:ℚ) (533282691218,535585127526), powerIntervalFromScaled (29208397596647413/200000000000000000:ℚ) (596846607485,599324281220)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (105/256:ℚ) (1458715376453,1471773800269), powerIntervalFromScaled (53/128:ℚ) (1488889077350,1502075231601)⟩ ![
    ⟨⟨powerIntervalFromScaled (9319736267/8565824000:ℚ) (11988480003334,11998597031993), powerIntervalFromScaled (13985724557/12848736000:ℚ) (11999767029785,12009946150461)⟩,⟨powerIntervalFromScaled (91193259241128357/1000000000000000000:ℚ) (299381166398,300928974443), powerIntervalFromScaled (98229521459013169/1000000000000000000:ℚ) (333823872106,335496050369)⟩⟩,
    ⟨⟨powerIntervalFromScaled (195903288947/205579776000:ℚ) (9010989667314,9015335187674), powerIntervalFromScaled (98092560631/102789888000:ℚ) (9039014146988,9043243175826)⟩,⟨powerIntervalFromScaled (387863556704628357/1000000000000000000:ℚ) (2496702931837,2501799926575), powerIntervalFromScaled (395978555061013169/1000000000000000000:ℚ) (2573606881464,2578745892464)⟩⟩,
    ⟨⟨powerIntervalFromScaled (80994733521/68526592000:ℚ) (14324680403613,14348645888157), powerIntervalFromScaled (40544338813/34263296000:ℚ) (14360426260975,14384618295613)⟩,⟨powerIntervalFromScaled (135390518568886831/1000000000000000000:ℚ) (534165470044,536470413612), powerIntervalFromScaled (146273955274071643/1000000000000000000:ℚ) (598236061523,600717450290)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (53/128:ℚ) (1488889077350,1502075231601), powerIntervalFromScaled (107/256:ℚ) (1519394796471,1532707196709)⟩ ![
    ⟨⟨powerIntervalFromScaled (13985724557/12848736000:ℚ) (11999767029785,12009946150461), powerIntervalFromScaled (27983689427/25697472000:ℚ) (12011059737751,12021301031388)⟩,⟨powerIntervalFromScaled (1869208584497643/20000000000000000:ℚ) (310348742779,311936758031), powerIntervalFromScaled (100555154887177221/1000000000000000000:ℚ) (345466832105,347179838166)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98092560631/102789888000:ℚ) (9039014146988,9043243175826), powerIntervalFromScaled (196466953577/205579776000:ℚ) (9067085365966,9071197307416)⟩,⟨powerIntervalFromScaled (7769416032441643/20000000000000000:ℚ) (2502431972836,2507532216400), powerIntervalFromScaled (396630443166877221/1000000000000000000:ℚ) (2579816742537,2584958997455)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40544338813/34263296000:ℚ) (14360426260975,14384618295613), powerIntervalFromScaled (81182621731/68526592000:ℚ) (14396219774848,14420639078930)⟩,⟨powerIntervalFromScaled (135510768231822779/1000000000000000000:ℚ) (534860707563,537167624223), powerIntervalFromScaled (2929467510586357/20000000000000000:ℚ) (599431382621,601915963554)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (107/256:ℚ) (1519394796471,1532707196709), powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470)⟩ ![
    ⟨⟨powerIntervalFromScaled (27983689427/25697472000:ℚ) (12011059737751,12021301031388), powerIntervalFromScaled (466598829/428291200:ℚ) (12022358127607,12032661675178)⟩,⟨powerIntervalFromScaled (95764464285438199/1000000000000000000:ℚ) (321622154777,323250902643), powerIntervalFromScaled (10291754666371043/100000000000000000:ℚ) (357422740840,359177069908)⟩⟩,
    ⟨⟨powerIntervalFromScaled (196466953577/205579776000:ℚ) (9067085365966,9071197307416), powerIntervalFromScaled (49187196473/51394944000:ℚ) (9095203334984,9099197592379)⟩,⟨powerIntervalFromScaled (389110872565338199/1000000000000000000:ℚ) (2508475221106,2513578870773), powerIntervalFromScaled (39731498384221043/100000000000000000:ℚ) (2586342762361,2591488402666)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81182621731/68526592000:ℚ) (14396219774848,14420639078930), powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070)⟩,⟨powerIntervalFromScaled (13559845704598957/100000000000000000:ℚ) (535367871684,537676226842), powerIntervalFromScaled (146640192903761801/1000000000000000000:ℚ) (600431864322,602919114391)⟩⟩]))

private theorem secondRLRRLRLChecked : secondRLRRLRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) false)=true :=
  by decide +kernel

private def secondRLRRLRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (27/64:ℚ) (1550233033006,1563670161470), powerIntervalFromScaled (109/256:ℚ) (1581404282243,1594964588075)⟩ ![
    ⟨⟨powerIntervalFromScaled (466598829/428291200:ℚ) (12022358127607,12032661675178), powerIntervalFromScaled (28008170053/25697472000:ℚ) (12033662199724,12044028082235)⟩,⟨powerIntervalFromScaled (49052710337776807/500000000000000000:ℚ) (333206148309,334876143880), powerIntervalFromScaled (4212669954877187/40000000000000000:ℚ) (369696289993,371492426472)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49187196473/51394944000:ℚ) (9095203334984,9099197592379), powerIntervalFromScaled (197030618207/205579776000:ℚ) (9123368064766,9127244040642)⟩,⟨powerIntervalFromScaled (194891912417426807/500000000000000000:ℚ) (2514833907256,2519941117701), powerIntervalFromScaled (15921289125369187/40000000000000000:ℚ) (2593186172362,2598335336691)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20319141459/17131648000:ℚ) (14432060953512,14456708247070), powerIntervalFromScaled (81370509941/68526592000:ℚ) (14467949805235,14492825808989)⟩,⟨powerIntervalFromScaled (5426141348742813/40000000000000000:ℚ) (535686495595,537995754121), powerIntervalFromScaled (73387175999923193/500000000000000000:ℚ) (601236863252,603726259156)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (109/256:ℚ) (1581404282243,1594964588075), powerIntervalFromScaled (55/128:ℚ) (1612909035633,1626590935093)⟩ ![
    ⟨⟨powerIntervalFromScaled (28008170053/25697472000:ℚ) (12033662199724,12044028082235), powerIntervalFromScaled (14010205183/12848736000:ℚ) (12044971954475,12055400252961)⟩,⟨powerIntervalFromScaled (100483354208160867/1000000000000000000:ℚ) (345105480048,346817227778), powerIntervalFromScaled (107752813187102517/1000000000000000000:ℚ) (382292181659,384130598837)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197030618207/205579776000:ℚ) (9123368064766,9127244040642), powerIntervalFromScaled (98656225261/102789888000:ℚ) (9151579566023,9155336662118)⟩,⟨powerIntervalFromScaled (390489713292460867/1000000000000000000:ℚ) (2521509294698,2526620217831), powerIntervalFromScaled (398782226682902517/1000000000000000000:ℚ) (2600348236059,2605501060065)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81370509941/68526592000:ℚ) (14467949805235,14492825808989), powerIntervalFromScaled (40732227023/34263296000:ℚ) (14503886338279,14528991773631)⟩,⟨powerIntervalFromScaled (135675947363997483/1000000000000000000:ℚ) (535816177943,538125804067), powerIntervalFromScaled (146875797858839133/1000000000000000000:ℚ) (601845799237,604336817287)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (55/128:ℚ) (1612909035633,1626590935093), powerIntervalFromScaled (111/256:ℚ) (1644747780852,1658549657528)⟩ ![
    ⟨⟨powerIntervalFromScaled (14010205183/12848736000:ℚ) (12044971954475,12055400252961), powerIntervalFromScaled (9344216893/8565824000:ℚ) (12056287392233,12066778187760)⟩,⟨powerIntervalFromScaled (102898320263297777/1000000000000000000:ℚ) (357324917167,359078910549), powerIntervalFromScaled (13778223860284379/125000000000000000:ℚ) (395215128071,397096287809)⟩⟩,
    ⟨⟨powerIntervalFromScaled (98656225261/102789888000:ℚ) (9151579566023,9155336662118), powerIntervalFromScaled (197594282837/205579776000:ℚ) (9179837849452,9183475466706)⟩,⟨powerIntervalFromScaled (391228592368697777/1000000000000000000:ℚ) (2528502679731,2533617464541), powerIntervalFromScaled (49945628715934379/125000000000000000:ℚ) (2607830249128,2612986865320)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40732227023/34263296000:ℚ) (14503886338279,14528991773631), powerIntervalFromScaled (81558398151/68526592000:ℚ) (14539870560897,14565206149933)⟩,⟨powerIntervalFromScaled (16958205937265621/125000000000000000:ℚ) (535756583062,538066040264), powerIntervalFromScaled (146944475954002223/1000000000000000000:ℚ) (602258155457,604750271468)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (111/256:ℚ) (1644747780852,1658549657528), powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884)⟩ ![
    ⟨⟨powerIntervalFromScaled (9344216893/8565824000:ℚ) (12056287392233,12066778187760), powerIntervalFromScaled (1752805687/1606092000:ℚ) (12067608513370,12078161887034)⟩,⟨powerIntervalFromScaled (26337593448874797/250000000000000000:ℚ) (369869237096,371665958344), powerIntervalFromScaled (28183933208950449/250000000000000000:ℚ) (408469851353,410394203775)⟩⟩,
    ⟨⟨powerIntervalFromScaled (197594282837/205579776000:ℚ) (9179837849452,9183475466706), powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296)⟩,⟨powerIntervalFromScaled (98000129017324797/250000000000000000:ℚ) (2535815391615,2540934184012), powerIntervalFromScaled (100095171778475449/250000000000000000:ℚ) (2615633539458,2620794077048)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81558398151/68526592000:ℚ) (14539870560897,14565206149933), powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823)⟩,⟨powerIntervalFromScaled (33905646007649551/250000000000000000:ℚ) (535507441230,537816192133), powerIntervalFromScaled (36745083045850203/250000000000000000:ℚ) (602473478634,604966167811)⟩⟩]))

private theorem secondRLRRLRRChecked : secondRLRRLRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true) true)=true :=
  by decide +kernel

private def secondRLRRLR : SmallRowFastTree := .split secondRLRRLRL secondRLRRLRR

private theorem secondRLRRLRChecked : secondRLRRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRRLRLChecked secondRLRRLRRChecked

private def secondRLRRL : SmallRowFastTree := .split secondRLRRLL secondRLRRLR

private theorem secondRLRRLChecked : secondRLRRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRLLChecked secondRLRRLRChecked

private def secondRLRRRLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (7/16:ℚ) (1676921001868,1690841206884), powerIntervalFromScaled (113/256:ℚ) (1709429179000,1723466031219)⟩ ![
    ⟨⟨powerIntervalFromScaled (1752805687/1606092000:ℚ) (12067608513370,12078161887034), powerIntervalFromScaled (5611426261/5139494400:ℚ) (12078935318258,12089551351187)⟩,⟨powerIntervalFromScaled (26959892335238123/250000000000000000:ℚ) (382743227291,384583147025), powerIntervalFromScaled (115282689537535411/1000000000000000000:ℚ) (422061083277,424029066469)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12367257197/12848736000:ℚ) (9208142925738,9211660464296), powerIntervalFromScaled (11656349851/12092928000:ℚ) (9236494805555,9239891664766)⟩,⟨powerIntervalFromScaled (98201384495763123/250000000000000000:ℚ) (2543448792648,2548571735299), powerIntervalFromScaled (401229248300735411/1000000000000000000:ℚ) (2623759467196,2628924051934)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5103271391/4282912000:ℚ) (14575902481335,14601468946823), powerIntervalFromScaled (81746286361/68526592000:ℚ) (14611982107830,14637780173221)⟩,⟨powerIntervalFromScaled (135546707258964589/1000000000000000000:ℚ) (535068548974,537376055232), powerIntervalFromScaled (36745828215611877/250000000000000000:ℚ) (602491379254,604984116075)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (113/256:ℚ) (1709429179000,1723466031219), powerIntervalFromScaled (57/128:ℚ) (1742272788976,1756424575205)⟩ ![
    ⟨⟨powerIntervalFromScaled (5611426261/5139494400:ℚ) (12078935318258,12089551351187), powerIntervalFromScaled (4678228603/4282912000:ℚ) (12090267807268,12100946580619)⟩,⟨powerIntervalFromScaled (110365961024751/1000000000000000:ℚ) (395951685024,397835261954), powerIntervalFromScaled (23573342219098529/200000000000000000:ℚ) (435993565035,438005604740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (11656349851/12092928000:ℚ) (9236494805555,9239891664766), powerIntervalFromScaled (99219889891/102789888000:ℚ) (9264893499560,9268169077979)⟩,⟨powerIntervalFromScaled (393643711288751/1000000000000000:ℚ) (2551404278219,2556531510392), powerIntervalFromScaled (80422152473158529/200000000000000000:ℚ) (2632209424772,2637378178796)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81746286361/68526592000:ℚ) (14611982107830,14637780173221), powerIntervalFromScaled (40920115233/34263296000:ℚ) (14648109448610,14674139838038)⟩,⟨powerIntervalFromScaled (27087593572341471/200000000000000000:ℚ) (534439769401,536745491593), powerIntervalFromScaled (146953364717149/1000000000000000:ℚ) (602311531818,604803789921)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (57/128:ℚ) (1742272788976,1756424575205), powerIntervalFromScaled (115/256:ℚ) (1775452304995,1789717280180)⟩ ![
    ⟨⟨powerIntervalFromScaled (4678228603/4282912000:ℚ) (12090267807268,12100946580619), powerIntervalFromScaled (28081611931/25697472000:ℚ) (12101605980774,12112347575735)⟩,⟨powerIntervalFromScaled (7058100160408409/62500000000000000:ℚ) (409499417168,411427097785), powerIntervalFromScaled (6024392362090921/50000000000000000:ℚ) (450272047027,452328556347)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99219889891/102789888000:ℚ) (9264893499560,9268169077979), powerIntervalFromScaled (198721612097/205579776000:ℚ) (9293339018402,9296492713790)⟩,⟨powerIntervalFromScaled (24657193047564659/62500000000000000:ℚ) (2559683276847,2564814934245), powerIntervalFromScaled (20151263900630921/50000000000000000:ℚ) (2640984836934,2646157878607)⟩⟩,
    ⟨⟨powerIntervalFromScaled (40920115233/34263296000:ℚ) (14648109448610,14674139838038), powerIntervalFromScaled (81934174571/68526592000:ℚ) (14684284511897,14710547950175)⟩,⟨powerIntervalFromScaled (6764815844619079/50000000000000000:ℚ) (533621032586,535924430103), powerIntervalFromScaled (9180652179841591/62500000000000000:ℚ) (601933675136,604424927203)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (115/256:ℚ) (1775452304995,1789717280180), powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204)⟩ ![
    ⟨⟨powerIntervalFromScaled (28081611931/25697472000:ℚ) (12101605980774,12112347575735), powerIntervalFromScaled (7023463061/6424368000:ℚ) (12112949839147,12123754336935)⟩,⟨powerIntervalFromScaled (23106109457696231/200000000000000000:ℚ) (423391240011,425363458282), powerIntervalFromScaled (30786536834675219/250000000000000000:ℚ) (464901288652,467002667751)⟩⟩,
    ⟨⟨powerIntervalFromScaled (198721612097/205579776000:ℚ) (9293339018402,9296492713790), powerIntervalFromScaled (49750861103/51394944000:ℚ) (9321831372714,9324862582038)⟩,⟨powerIntervalFromScaled (79083944555636231/200000000000000000:ℚ) (2568287250228,2573423464831), powerIntervalFromScaled (100993210893975219/250000000000000000:ℚ) (2650087160749,2655264604498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (81934174571/68526592000:ℚ) (14684284511897,14710547950175), powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528)⟩,⟨powerIntervalFromScaled (33780426443399781/250000000000000000:ℚ) (532612335987,534912866920), powerIntervalFromScaled (29358894174163769/200000000000000000:ℚ) (601357612649,603847330290)⟩⟩]))

private theorem secondRLRRRLLChecked : secondRLRRRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false) false)=true :=
  by decide +kernel

private def secondRLRRRLR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (29/64:ℚ) (1808968196782,1823344584204), powerIntervalFromScaled (117/256:ℚ) (1842820930643,1857306922110)⟩ ![
    ⟨⟨powerIntervalFromScaled (7023463061/6424368000:ℚ) (12112949839147,12123754336935), powerIntervalFromScaled (9368697519/8565824000:ℚ) (12124299382757,12135166864623)⟩,⟨powerIntervalFromScaled (59084424060304679/500000000000000000:ℚ) (437631979069,439649156128), powerIntervalFromScaled (12584166038472259/100000000000000000:ℚ) (479886058120,482032693932)⟩⟩,
    ⟨⟨powerIntervalFromScaled (49750861103/51394944000:ℚ) (9321831372714,9324862582038), powerIntervalFromScaled (199285276727/205579776000:ℚ) (9350370573117,9353278692554)⟩,⟨powerIntervalFromScaled (198178832663754679/500000000000000000:ℚ) (2577217693246,2582358593146), powerIntervalFromScaled (40495350702802259/100000000000000000:ℚ) (2659517885613,2664699841773)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20507029669/17131648000:ℚ) (14720507305905,14747004518528), powerIntervalFromScaled (82122062781/68526592000:ℚ) (14756777838837,14783509551980)⟩,⟨powerIntervalFromScaled (13491408629107741/100000000000000000:ℚ) (531413744906,533710865941), powerIntervalFromScaled (73332710307545321/500000000000000000:ℚ) (600583212790,603070866421)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (117/256:ℚ) (1842820930643,1857306922110), powerIntervalFromScaled (59/128:ℚ) (1877010969518,1891604725558)⟩ ![
    ⟨⟨powerIntervalFromScaled (9368697519/8565824000:ℚ) (12124299382757,12135166864623), powerIntervalFromScaled (2811833287/2569747200:ℚ) (12135654611978,12146585159200)⟩,⟨powerIntervalFromScaled (120844557607680467/1000000000000000000:ℚ) (452226468911,454289012760), powerIntervalFromScaled (64287217510375051/500000000000000000:ℚ) (495231132267,497423398201)⟩⟩,
    ⟨⟨powerIntervalFromScaled (199285276727/205579776000:ℚ) (9350370573117,9353278692554), powerIntervalFromScaled (99783554521/102789888000:ℚ) (9378956630220,9381741055155)⟩,⟨powerIntervalFromScaled (397328968012180467/1000000000000000000:ℚ) (2586476133998,2591621843236), powerIntervalFromScaled (202983657992375051/500000000000000000:ℚ) (2669278533242,2674465107893)⟩⟩,
    ⟨⟨powerIntervalFromScaled (82122062781/68526592000:ℚ) (14756777838837,14783509551980), powerIntervalFromScaled (41108003443/34263296000:ℚ) (14793096118892,14820063059409)⟩,⟨powerIntervalFromScaled (67336705293624949/500000000000000000:ℚ) (530025392993,532318559294), powerIntervalFromScaled (146503232413219533/1000000000000000000:ℚ) (599610409378,602095468109)⟩⟩])) (.leaf ⟨powerIntervalFromScaled (59/128:ℚ) (1877010969518,1891604725558), powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141)⟩ ![
    ⟨⟨powerIntervalFromScaled (2811833287/2569747200:ℚ) (12135654611978,12146585159200), powerIntervalFromScaled (1172617229/1070728000:ℚ) (12158382128734,12169439050628)⟩,⟨powerIntervalFromScaled (61207372479387671/500000000000000000:ℚ) (460861417914,462950474958), powerIntervalFromScaled (135288053388460429/1000000000000000000:ℚ) (533573282174,535876544053)⟩⟩,
    ⟨⟨powerIntervalFromScaled (99783554521/102789888000:ℚ) (9378956630220,9381741055155), powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822)⟩,⟨powerIntervalFromScaled (197739096219687671/500000000000000000:ℚ) (2568843670409,2573980178267), powerIntervalFromScaled (410957851564260429/1000000000000000000:ℚ) (2717490980134,2722699601515)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41108003443/34263296000:ℚ) (14793096118892,14820063059409), powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659)⟩,⟨powerIntervalFromScaled (130456097302939571/1000000000000000000:ℚ) (505885774031,508109308985), powerIntervalFromScaled (74986451572162329/500000000000000000:ℚ) (620530221105,623070575667)⟩⟩])

private theorem secondRLRRRLRChecked : secondRLRRRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false) true)=true :=
  by decide +kernel

private def secondRLRRRL : SmallRowFastTree := .split secondRLRRRLL secondRLRRRLR

private theorem secondRLRRRLChecked : secondRLRRRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) false)=true :=
  SmallRowFastTree.check_split secondRLRRRLLChecked secondRLRRRLRChecked

private def secondRLRRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (15/32:ℚ) (1946404797569,1961208440141), powerIntervalFromScaled (61/128:ℚ) (2017153319145,2032159119600)⟩ ![
    ⟨⟨powerIntervalFromScaled (1172617229/1070728000:ℚ) (12158382128734,12169439050628), powerIntervalFromScaled (14083647061/12848736000:ℚ) (12181132392384,12192316014431)⟩,⟨powerIntervalFromScaled (127952521173958561/1000000000000000000:ℚ) (491725499607,493907403757), powerIntervalFromScaled (352540847211931/2500000000000000:ℚ) (566997051375,569393745342)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25016346709/25697472000:ℚ) (9436269356900,9438804575822), powerIntervalFromScaled (100347219151/102789888000:ℚ) (9493769637373,9496053222343)⟩,⟨powerIntervalFromScaled (397578800382758561/1000000000000000000:ℚ) (2588859235515,2594006174772), powerIntervalFromScaled (1033069040170431/2500000000000000:ℚ) (2739509120914,2744727391105)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10300486887/8565824000:ℚ) (14865875953116,14893315531659), powerIntervalFromScaled (41295891653/34263296000:ℚ) (14938846873995,14966762006122)⟩,⟨powerIntervalFromScaled (324332608883569/2500000000000000:ℚ) (501783071220,503994605195), powerIntervalFromScaled (149492077995141439/1000000000000000000:ℚ) (617617591285,620150310189)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (61/128:ℚ) (2017153319145,2032159119600), powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868)⟩ ![
    ⟨⟨powerIntervalFromScaled (14083647061/12848736000:ℚ) (12181132392384,12192316014431), powerIntervalFromScaled (7047943687/6424368000:ℚ) (12203905405895,12215216053819)⟩,⟨powerIntervalFromScaled (26728151452952501/200000000000000000:ℚ) (524081578288,526357752800), powerIntervalFromScaled (36723655666441623/250000000000000000:ℚ) (601958818004,604450137025)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100347219151/102789888000:ℚ) (9493769637373,9496053222343), powerIntervalFromScaled (50314525733/51394944000:ℚ) (9551457556056,9553487072837)⟩,⟨powerIntervalFromScaled (79962731072592501/200000000000000000:ℚ) (2610208034665,2615365849402), powerIntervalFromScaled (103907724541716623/250000000000000000:ℚ) (2762883853490,2768112082277)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41295891653/34263296000:ℚ) (14938846873995,14966762006122), powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504)⟩,⟨powerIntervalFromScaled (32219206373833377/250000000000000000:ℚ) (496938515003,499135814276), powerIntervalFromScaled (29775578540747499/200000000000000000:ℚ) (613903457615,616426410290)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (31/64:ℚ) (2089260121866,2104460107868), powerIntervalFromScaled (63/128:ℚ) (2162728744282,2178114702596)⟩ ![
    ⟨⟨powerIntervalFromScaled (7047943687/6424368000:ℚ) (12203905405895,12215216053819), powerIntervalFromScaled (4702709229/4282912000:ℚ) (12226701172230,12238139172001)⟩,⟨powerIntervalFromScaled (69739928741303477/500000000000000000:ℚ) (557968735208,560340485242), powerIntervalFromScaled (38230819076887081/250000000000000000:ℚ) (638497184503,641084198815)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50314525733/51394944000:ℚ) (9551457556056,9553487072837), powerIntervalFromScaled (100910883781/102789888000:ℚ) (9609333197171,9611106205234)⟩,⟨powerIntervalFromScaled (201091577079653477/500000000000000000:ℚ) (2632903736266,2638072831095), powerIntervalFromScaled (104542015322862081/250000000000000000:ℚ) (2787629039037,2792867493498)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20694917879/17131648000:ℚ) (15012008946820,15040402553504), powerIntervalFromScaled (41483779863/34263296000:ℚ) (15085362236755,15114237244378)⟩,⟨powerIntervalFromScaled (31971769446237919/250000000000000000:ℚ) (491357065275,493537878290), powerIntervalFromScaled (74064974877546523/500000000000000000:ℚ) (609390073712,611901113959)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (63/128:ℚ) (2162728744282,2178114702596), powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529)⟩ ![
    ⟨⟨powerIntervalFromScaled (4702709229/4282912000:ℚ) (12226701172230,12238139172001), powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181)⟩,⟨powerIntervalFromScaled (72735110272918429/500000000000000000:ℚ) (593426178092,595894686171), powerIntervalFromScaled (159102666322618801/1000000000000000000:ℚ) (676650874638,679334527402)⟩⟩,
    ⟨⟨powerIntervalFromScaled (100910883781/102789888000:ℚ) (9609333197171,9611106205234), powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279)⟩,⟨powerIntervalFromScaled (202343844018018429/500000000000000000:ℚ) (2656960539314,2662141276702), powerIntervalFromScaled (420839463828518801/1000000000000000000:ℚ) (2813759047632,2819007949497)⟩⟩,
    ⟨⟨powerIntervalFromScaled (41483779863/34263296000:ℚ) (15085362236755,15114237244378), powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181)⟩,⟨powerIntervalFromScaled (126763440129881199/1000000000000000000:ℚ) (485044887490,487206943179), powerIntervalFromScaled (73623928577081571/500000000000000000:ℚ) (604080785729,606577749791)⟩⟩]))

private theorem secondRLRRRRChecked : secondRLRRRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true) true)=true :=
  by decide +kernel

private def secondRLRRR : SmallRowFastTree := .split secondRLRRRL secondRLRRRR

private theorem secondRLRRRChecked : secondRLRRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRRLChecked secondRLRRRRChecked

private def secondRLRR : SmallRowFastTree := .split secondRLRRL secondRLRRR

private theorem secondRLRRChecked : secondRLRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true) true)=true :=
  SmallRowFastTree.check_split secondRLRRLChecked secondRLRRRChecked

private def secondRLR : SmallRowFastTree := .split secondRLRL secondRLRR

private theorem secondRLRChecked : secondRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false) true)=true :=
  SmallRowFastTree.check_split secondRLRLChecked secondRLRRChecked

private def secondRL : SmallRowFastTree := .split secondRLL secondRLR

private theorem secondRLChecked : secondRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) false)=true :=
  SmallRowFastTree.check_split secondRLLChecked secondRLRChecked

private def secondRRLLL : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (1/2:ℚ) (2237562677318,2253126156529), powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253)⟩ ![
    ⟨⟨powerIntervalFromScaled (882523/803046:ℚ) (12249519694354,12261085372181), powerIntervalFromScaled (2357474771/2141456000:ℚ) (12295225017805,12307047031346)⟩,⟨powerIntervalFromScaled (74656501211936771/500000000000000000:ℚ) (616533941650,619063814531), powerIntervalFromScaled (174199225168414557/1000000000000000000:ℚ) (772759691296,775673094927)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1581136189/1606092000:ℚ) (9667396644739,9668910697279), powerIntervalFromScaled (50878190363/51394944000:ℚ) (9784087294341,9785076070376)⟩,⟨powerIntervalFromScaled (200755049260436771/500000000000000000:ℚ) (2626450685816,2631616602762), powerIntervalFromScaled (432411530129914557/1000000000000000000:ℚ) (2927838766506,2933129143828)⟩⟩,
    ⟨⟨powerIntervalFromScaled (649651937/535364000:ℚ) (15158906808840,15188266149181), powerIntervalFromScaled (20882806089/17131648000:ℚ) (15306570058992,15336906881658)⟩,⟨powerIntervalFromScaled (116739486280185443/1000000000000000000:ℚ) (429898155225,431891002397), powerIntervalFromScaled (76836491303663229/500000000000000000:ℚ) (643088562824,645687380467)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (33/64:ℚ) (2391340209053,2407232436253), powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209)⟩ ![
    ⟨⟨powerIntervalFromScaled (2357474771/2141456000:ℚ) (12295225017805,12307047031346), powerIntervalFromScaled (208372489/188952000:ℚ) (12341021399904,12353101056911)⟩,⟨powerIntervalFromScaled (162048938343597757/1000000000000000000:ℚ) (695087961588,697817165687), powerIntervalFromScaled (187623431938579721/1000000000000000000:ℚ) (861551145761,864661071958)⟩⟩,
    ⟨⟨powerIntervalFromScaled (50878190363/51394944000:ℚ) (9784087294341,9785076070376), powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423)⟩,⟨powerIntervalFromScaled (407160662992397757/1000000000000000000:ℚ) (2680782253077,2685974203634), powerIntervalFromScaled (438737204284979721/1000000000000000000:ℚ) (2990803876746,2996114330261)⟩⟩,
    ⟨⟨powerIntervalFromScaled (20882806089/17131648000:ℚ) (15306570058992,15336906881658), powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769)⟩,⟨powerIntervalFromScaled (113511072180120279/1000000000000000000:ℚ) (412592302774,414529958600), powerIntervalFromScaled (151273487142202243/1000000000000000000:ℚ) (628430351935,630991316074)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (17/32:ℚ) (2550619742988,2566804119209), powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151)⟩ ![
    ⟨⟨powerIntervalFromScaled (208372489/188952000:ℚ) (12341021399904,12353101056911), powerIntervalFromScaled (7096904939/6424368000:ℚ) (12386908864273,12399247474434)⟩,⟨powerIntervalFromScaled (43849022588403443/250000000000000000:ℚ) (780550958483,783482184349), powerIntervalFromScaled (201657627322381119/1000000000000000000:ℚ) (957590012771,960897342756)⟩⟩,
    ⟨⟨powerIntervalFromScaled (25580011339/25697472000:ℚ) (9901530173120,9901983810423), powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019634532808,10019725946232)⟩,⟨powerIntervalFromScaled (103337060793453443/250000000000000000:ℚ) (2740680857241,2745899633601), powerIntervalFromScaled (445606750000781119/1000000000000000000:ℚ) (3059662404065,3064992583148)⟩⟩,
    ⟨⟨powerIntervalFromScaled (616963241/503872000:ℚ) (15454999215098,15486325311769), powerIntervalFromScaled (21070694299/17131648000:ℚ) (15604194793004,15636521998232)⟩,⟨powerIntervalFromScaled (109740154197018881/1000000000000000000:ℚ) (392666606263,394539386760), powerIntervalFromScaled (37082840506546557/250000000000000000:ℚ) (610604434663,613118684870)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (35/64:ℚ) (2715427625452,2731865737151), powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862)⟩ ![
    ⟨⟨powerIntervalFromScaled (7096904939/6424368000:ℚ) (12386908864273,12399247474434), powerIntervalFromScaled (592428771/535364000:ℚ) (12432887434499,12445486309438)⟩,⟨powerIntervalFromScaled (47339356737699147/250000000000000000:ℚ) (873241961469,876376727208), powerIntervalFromScaled (108152253522120939/500000000000000000:ℚ) (1061191445178,1064695832850)⟩⟩,
    ⟨⟨powerIntervalFromScaled (51441854993/51394944000:ℚ) (10019634532808,10019725946232), powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758)⟩,⟨powerIntervalFromScaled (105009632579699147/250000000000000000:ℚ) (2805916689387,2811162493312), powerIntervalFromScaled (226515970095370939/500000000000000000:ℚ) (3134647711362,3139996781319)⟩⟩,
    ⟨⟨powerIntervalFromScaled (21070694299/17131648000:ℚ) (15604194793004,15636521998232), powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670)⟩,⟨powerIntervalFromScaled (52712042914429061/500000000000000000:ℚ) (370248458872,372046461929), powerIntervalFromScaled (36210922968100853/250000000000000000:ℚ) (589685329744,592143780279)⟩⟩]))

private theorem secondRRLLLChecked : secondRRLLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) false)=true :=
  by decide +kernel

private def secondRRLLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (9/16:ℚ) (2885789559543,2902441215862), powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358)⟩ ![
    ⟨⟨powerIntervalFromScaled (592428771/535364000:ℚ) (12432887434499,12445486309438), powerIntervalFromScaled (3566812939/3212184000:ℚ) (12525117986700,12538241333791)⟩,⟨powerIntervalFromScaled (199293469461004567/1000000000000000000:ℚ) (941186935147,944461595262), powerIntervalFromScaled (126026875925087651/500000000000000000:ℚ) (1327754845118,1331700826510)⟩⟩,
    ⟨⟨powerIntervalFromScaled (12930921827/12848736000:ℚ) (10138028850052,10138675275758), powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224)⟩,⟨powerIntervalFromScaled (415233879117704567/1000000000000000000:ℚ) (2759018032514,2764244634436), powerIntervalFromScaled (240769805147437651/500000000000000000:ℚ) (3427827839120,3433226018760)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5291159601/4282912000:ℚ) (15754157306594,15787497497670), powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568)⟩,⟨powerIntervalFromScaled (40036617679662349/500000000000000000:ℚ) (247446608155,248795570179), powerIntervalFromScaled (156061112316695433/1000000000000000000:ℚ) (657783430769,660419702388)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (19/32:ℚ) (3243275376833,3260226616358), powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770)⟩ ![
    ⟨⟨powerIntervalFromScaled (3566812939/3212184000:ℚ) (12525117986700,12538241333791), powerIntervalFromScaled (894763313/803046000:ℚ) (12617713244518,12631366333407)⟩,⟨powerIntervalFromScaled (230294287629380577/1000000000000000000:ℚ) (1163243633902,1166927542344), powerIntervalFromScaled (28569578745358213/100000000000000000:ℚ) (1595276082291,1599585523225)⟩⟩,
    ⟨⟨powerIntervalFromScaled (26143675969/25697472000:ℚ) (10377050704971,10378837237224), powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939)⟩,⟨powerIntervalFromScaled (431228791576180577/1000000000000000000:ℚ) (2916113188435,2921399608482), powerIntervalFromScaled (50050251562648213/100000000000000000:ℚ) (3627398131744,3632808443673)⟩⟩,
    ⟨⟨powerIntervalFromScaled (10676263307/8565824000:ℚ) (16056385186670,16091787151568), powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120)⟩,⟨powerIntervalFromScaled (6743093254341787/100000000000000000:ℚ) (192372282880,193492588797), powerIntervalFromScaled (146488947541919423/1000000000000000000:ℚ) (599524752837,602009582972)⟩⟩])

private theorem secondRRLLRChecked : secondRRLLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false) true)=true :=
  by decide +kernel

private def secondRRLL : SmallRowFastTree := .split secondRRLLL secondRRLLR

private theorem secondRRLLChecked : secondRRLL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) false)=true :=
  SmallRowFastTree.check_split secondRRLLLChecked secondRRLLRChecked

private def secondRRLR : SmallRowFastTree := .split (.leaf ⟨powerIntervalFromScaled (5/8:ℚ) (3623271162387,3640340750770), powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588)⟩ ![
    ⟨⟨powerIntervalFromScaled (894763313/803046000:ℚ) (12617713244518,12631366333407), powerIntervalFromScaled (1801766939/1606092000:ℚ) (12803998626309,12818727069257)⟩,⟨powerIntervalFromScaled (254409958785519603/1000000000000000000:ℚ) (1345979184835,1349952279906), powerIntervalFromScaled (92449355324119543/250000000000000000:ℚ) (2328181559514,2333174146266)⟩⟩,
    ⟨⟨powerIntervalFromScaled (6606377071/6424368000:ℚ) (10619054218897,10622021293939), powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681)⟩,⟨powerIntervalFromScaled (424535025343119603/1000000000000000000:ℚ) (2850034062618,2855296877356), powerIntervalFromScaled (142415830964644543/250000000000000000:ℚ) (4384825692277,4390141970573)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2692551853/2141456000:ℚ) (16361686927820,16399198685120), powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894)⟩,⟨powerIntervalFromScaled (1149986758430457/250000000000000000:ℚ) (3764099754,3807973844), powerIntervalFromScaled (166057821878180397/1000000000000000000:ℚ) (720425806534,723216439415)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (11/16:ℚ) (4451527261820,4468238130588), powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353)⟩ ![
    ⟨⟨powerIntervalFromScaled (1801766939/1606092000:ℚ) (12803998626309,12818727069257), powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847)⟩,⟨powerIntervalFromScaled (16446363225173979/50000000000000000:ℚ) (1961079334416,1965780396455), powerIntervalFromScaled (454825337307305457/1000000000000000000:ℚ) (3152845048112,3158198302433)⟩⟩,
    ⟨⟨powerIntervalFromScaled (13494586457/12848736000:ℚ) (11112025378603,11117476403681), powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617)⟩,⟨powerIntervalFromScaled (23358806046323979/50000000000000000:ℚ) (3279070089216,3284448165901), powerIntervalFromScaled (624022662077905457/1000000000000000000:ℚ) (5011234387408,5016325560902)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5479047811/4282912000:ℚ) (16981528132072,17023404875894), powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (6816539724241021/50000000000000000:ℚ) (539609430503,541929788568)⟩⟩])

private theorem secondRRLRChecked : secondRRLR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false) true)=true :=
  by decide +kernel

private def secondRRL : SmallRowFastTree := .split secondRRLL secondRRLR

private theorem secondRRLChecked : secondRRL.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) false)=true :=
  SmallRowFastTree.check_split secondRRLLChecked secondRRLRChecked

private def secondRRR : SmallRowFastTree := .split (.split (.leaf ⟨powerIntervalFromScaled (3/4:ℚ) (5371954541452,5387430942353), powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000)⟩ ![
    ⟨⟨powerIntervalFromScaled (151167271/133841000:ℚ) (12991745073060,13007570132847), powerIntervalFromScaled (365249513/321218400:ℚ) (13180954069363,13197897130842)⟩,⟨powerIntervalFromScaled (103422557150200147/250000000000000000:ℚ) (2744003667980,2749223875728), powerIntervalFromScaled (275068919980401/500000000000000:ℚ) (4166396483702,4171761222158)⟩⟩,
    ⟨⟨powerIntervalFromScaled (3444104693/3212184000:ℚ) (11616980210701,11625081568617), powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840)⟩,⟨powerIntervalFromScaled (129748059425250147/250000000000000000:ℚ) (3825406069133,3830812459407), powerIntervalFromScaled (343807163098351/500000000000000:ℚ) (5776853968356,5781514738056)⟩⟩,
    ⟨⟨powerIntervalFromScaled (1393247979/1070728000:ℚ) (17613712901052,17660150722730), powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (24366774148074853/250000000000000000:ℚ) (330034573836,331693336163)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (13/16:ℚ) (6385846551246,6399119858000), powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085)⟩ ![
    ⟨⟨powerIntervalFromScaled (365249513/321218400:ℚ) (13180954069363,13197897130842), powerIntervalFromScaled (919243939/803046000:ℚ) (13371627091320,13389709660826)⟩,⟨powerIntervalFromScaled (254422281827430087/500000000000000000:ℚ) (3716320068829,3721730534436), powerIntervalFromScaled (131172177252142873/200000000000000000:ℚ) (5390237309306,5395135393740)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14058251087/12848736000:ℚ) (12133955930022,12144877039840), powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509)⟩,⟨powerIntervalFromScaled (290062645743280087/500000000000000000:ℚ) (4503310984475,4508594234450), powerIntervalFromScaled (152112140038962873/200000000000000000:ℚ) (6696491372176,6700439187788)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5666936021/4282912000:ℚ) (18258272753661,18309470382773), powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841)⟩,⟨powerIntervalFromScaled (0:ℚ) (0,2), powerIntervalFromScaled (29625803566182873/200000000000000000:ℚ) (609384456711,611895482102)⟩⟩])) (.split (.leaf ⟨powerIntervalFromScaled (7/8:ℚ) (7494409067807,7504423141085), powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163)⟩ ![
    ⟨⟨powerIntervalFromScaled (919243939/803046000:ℚ) (13371627091320,13389709660826), powerIntervalFromScaled (616909397/535364000:ℚ) (13563765606645,13583009311410)⟩,⟨powerIntervalFromScaled (614526085026527583/1000000000000000000:ℚ) (4899897371414,4905037402166), powerIntervalFromScaled (772112427347907347/1000000000000000000:ℚ) (6846032152775,6849845780924)⟩⟩,
    ⟨⟨powerIntervalFromScaled (7170041701/6424368000:ℚ) (12662989109718,12676902382509), powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948)⟩,⟨powerIntervalFromScaled (650707366072727583/1000000000000000000:ℚ) (5328296514367,5333228907275), powerIntervalFromScaled (842976225508107347/1000000000000000000:ℚ) (7785935955061,7788800320134)⟩⟩,
    ⟨⟨powerIntervalFromScaled (2880440063/2141456000:ℚ) (18915238760336,18971397532841), powerIntervalFromScaled (5854824231/4282912000:ℚ) (19584641556706,19645965383975)⟩,⟨powerIntervalFromScaled (8230477770027583/1000000000000000000:ℚ) (8827857218,8919572692), powerIntervalFromScaled (217751260446307347/1000000000000000000:ℚ) (1071606677956,1075130026925)⟩⟩]) (.leaf ⟨powerIntervalFromScaled (15/16:ℚ) (8698772183231,8704388054163), powerIntervalFromScaled (1:ℚ) (9999999999999,10000000000002)⟩ ![
    ⟨⟨powerIntervalFromScaled (616909397/535364000:ℚ) (13563765606645,13583009311410), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (449501719667862769/500000000000000000:ℚ) (8555689321949,8557651025525)⟩⟩,
    ⟨⟨powerIntervalFromScaled (14621915717/12848736000:ℚ) (13204115704869,13221196500948), powerIntervalFromScaled (232871063/200761500:ℚ) (13757371074772,13777797662351)⟩,⟨powerIntervalFromScaled (730862074095676639/1000000000000000000:ℚ) (6316886389348,6321152550792), powerIntervalFromScaled (467484214756662769/500000000000000000:ℚ) (9061792869144,9063105060929)⟩⟩,
    ⟨⟨powerIntervalFromScaled (5854824231/4282912000:ℚ) (19584641556706,19645965383975), powerIntervalFromScaled (371798021/267682000:ℚ) (20266511356622,20333206695329)⟩,⟨powerIntervalFromScaled (75321170797876639/1000000000000000000:ℚ) (226231411384,227494686526), powerIntervalFromScaled (148457922164812769/500000000000000000:ℚ) (1687899445285,1692318716021)⟩⟩]))

private theorem secondRRRChecked : secondRRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true) true)=true :=
  by decide +kernel

private def secondRR : SmallRowFastTree := .split secondRRL secondRRR

private theorem secondRRChecked : secondRR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf (smallRowRayHalf smallRowRayRoot true) true)=true :=
  SmallRowFastTree.check_split secondRRLChecked secondRRRChecked

private def secondR : SmallRowFastTree := .split secondRL secondRR

private theorem secondRChecked : secondR.check smallRowParametersB5T27Pack4Fast true (smallRowRayHalf smallRowRayRoot true)=true :=
  SmallRowFastTree.check_split secondRLChecked secondRRChecked

private def second : SmallRowFastTree := .split secondL secondR

private theorem secondChecked : second.check smallRowParametersB5T27Pack4Fast true smallRowRayRoot=true :=
  SmallRowFastTree.check_split secondLChecked secondRChecked

theorem smallRow310TriangleB5T27Pack4Fast (p a b u v : ℝ)
    (hp : smallRowParametersB5T27Pack4Fast.exponents.Contains p) (hp' : 2<p)
    (h : smallRowParametersB5T27Pack4Fast.triangle.Contains a b) :
    SmallRowMomentBound p (1+1/(p-1)) (112769/100000)
      smallRowParametersB5T27Pack4Fast.wy smallRowParametersB5T27Pack4Fast.wz smallRowParametersB5T27Pack4Fast.ww u v (a*u+b*v) :=
  small_row_triangle_of_fast_trees first second firstChecked secondChecked (by decide +kernel) hp hp' h u v


end HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2

end

open scoped BigOperators

theorem solution :
  (∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(747574441/1606092000:ℚ),(232871063/401523000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(296642737/321218400:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9064852273129/8000000000000:ℚ)):ℝ)*|u|^p+(((2614652273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-45163/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(18788821/53536400:ℚ),(18788821/53536400:ℚ),(747574441/1606092000:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(296642737/321218400:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9184524273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4780164273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-340357/1000000:ℚ)):ℝ)*|t|^p) ∧
(∀ p a b u v : ℝ, (((63/20:ℚ)):ℝ)≤p → p≤(((79/25:ℚ)):ℝ) → 2<p →
    (∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i,w i)=1 ∧
      a=∑ i,w i*((![(12240313/100380750:ℚ),(18788821/53536400:ℚ),(18788821/53536400:ℚ)] : Fin 3 → ℚ) i:ℝ) ∧
      b=∑ i,w i*((![(519/500:ℚ),(649651937/803046000:ℚ),(519/500:ℚ)] : Fin 3 → ℚ) i:ℝ)) →
    let pow (x : ℝ) := |x|^(p-2)*x
    let t := a*u+b*v
    |pow t-(112769/100000:ℝ)*(pow u+pow v)|^(1+1/(p-1))≤
      (((9518650273129/8000000000000:ℚ)):ℝ)*|u|^p+(((4598434273129/8000000000000:ℚ)):ℝ)*|v|^p+(((-343533/1000000:ℚ)):ℝ)*|t|^p) :=
  ⟨fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket0.smallRow310TriangleB5T25Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket1.smallRow310TriangleB5T26Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h,
  fun p a b u v hpL hpU hp h => HlawkaSchatten.DiagonalConstruction.PortableSmallRowPacket2.smallRow310TriangleB5T27Pack4Fast p a b u v ⟨hpL,hpU⟩ hp h⟩

#print axioms solution
