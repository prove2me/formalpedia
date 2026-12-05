-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_05
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:43:06.554942+00:00
-- url     : https://prove2.me/submissions/c84888a1-d537-4244-85ed-70584cc83722

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Theorems.hex_5d.hex_be.Thm_Hlawka290_bridge_positive_noncyclic_inputs_05
import Theorems.hex_bf.hex_84.Thm_Hlawka290_bridge_positive_noncyclic_box_05_bounds_0
import Theorems.hex_37.hex_23.Thm_Hlawka290_bridge_positive_noncyclic_box_05_bounds_1

set_option Elab.async false

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem signed310TailRanges {p k A d : ℝ} {ρ : ℚ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p k A d X o s)
    (middle : ∀ i,signedPair X s i (o i 1)≤(ρ:ℝ)*signedPair X s i (o i 0)) :
    (tailRatioRanges ρ).Contains X o s := by
  intro i
  have H := chart.ordered i
  simpa only [tailRatioRanges,Rat.cast_zero,zero_mul] using
    And.intro (H.1.trans H.2.1) (And.intro (middle i) (And.intro H.1 (H.2.1.trans (middle i))))

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect0Lower : (2875539784057/2500000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (518319417643/1250000000000 : ℝ) ≤ (3/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(518319417643/1250000000000:ℚ)) (p:=(153/50:ℚ)) ⟨3, 2, -1⟩ ⟨518319417643, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (299770037289/2500000000000 : ℝ) ≤ (1/2 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(299770037289/2500000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -1⟩ ⟨299770037289, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (153456354903/100000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (2875539784057/2500000000000 : ℝ) ≤ (153456354903/100000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(153456354903/100000000000:ℚ)) (y:=(2875539784057/2500000000000:ℚ)) (p:=(50/153:ℚ)) ⟨153456354903, 100000000000, 0⟩ ⟨2875539784057, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(153456354903/100000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect0Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (7168085924367/5000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(20/61 : ℝ) ≤ (7168085924367/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(7168085924367/5000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨7168085924367, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect0 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (2875539784057/2500000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(7168085924367/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(1/2 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect0Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect0 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(57094703879/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (1/2 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(2875539784057/2500000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect0 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(57094703879/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/7168085924367:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (238077095677/500000000000 : ℝ)≤(5000000000000/7168085924367 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/7168085924367:ℚ)) (y:=(238077095677/500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 7168085924367, -1⟩ ⟨238077095677, 125000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2389361974789:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2632532940489/10000000000000 : ℝ)≤(1250000000000/2389361974789 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2389361974789:ℚ)) (y:=(2632532940489/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2389361974789, -1⟩ ⟨2632532940489, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(57094703879/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/7168085924367:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(57094703879/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (57094703879/500000000000 : ℝ)≤(2500000000000/7168085924367 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/7168085924367:ℚ)) (y:=(57094703879/500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 7168085924367, -2⟩ ⟨57094703879, 31250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect1Lower : (1 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (1 : ℝ) ≤ (1 : ℝ)^(50/153 : ℝ) := (by norm_num [Real.zero_rpow])
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect1Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (2683739680831/2500000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1/2 : ℝ)^(61/20 : ℝ) ≤ (1207420411157/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(1207420411157/10000000000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -1⟩ ⟨1207420411157, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (1/2 : ℝ)^(61/20 : ℝ) ≤ (1207420411157/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(1207420411157/10000000000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -1⟩ ⟨1207420411157, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) ≤ (2482968164463/2000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (2482968164463/2000000000000 : ℝ)^(20/61 : ℝ) ≤ (2683739680831/2500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2482968164463/2000000000000:ℚ)) (y:=(2683739680831/2500000000000:ℚ)) (p:=(20/61:ℚ)) ⟨2482968164463, 2000000000000, 0⟩ ⟨2683739680831, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect1 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(2683739680831/2500000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect1Lower.trans bracket.1,bracket.2.trans pairNormRect1Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect1 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(8640745612633/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1/2 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (2683739680831/2500000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect1 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(8640745612633/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(8640745612633/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/2683739680831:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(8640745612633/10000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (8640745612633/10000000000000 : ℝ)≤(2500000000000/2683739680831 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/2683739680831:ℚ)) (y:=(8640745612633/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨5000000000000, 2683739680831, -1⟩ ⟨8640745612633, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(41/20 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 0)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 0] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 1 ∧ x 1≤(1/2 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(41/20 : ℝ)≤(2414840822313/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(2414840822313/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨1, 1, -1⟩ ⟨2414840822313, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(41/20 : ℝ)≤(2414840822313/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(2414840822313/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨1, 1, -1⟩ ⟨2414840822313, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect2Lower : (2084074224913/2000000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (299770037289/2500000000000 : ℝ) ≤ (1/2 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(299770037289/2500000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -1⟩ ⟨299770037289, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (14377932041/1000000000000 : ℝ) ≤ (1/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/4:ℚ)) (y:=(14377932041/1000000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -2⟩ ⟨14377932041, 7812500000, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (5671429734783/5000000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (1/4 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (2084074224913/2000000000000 : ℝ) ≤ (5671429734783/5000000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5671429734783/5000000000000:ℚ)) (y:=(2084074224913/2000000000000:ℚ)) (p:=(50/153:ℚ)) ⟨5671429734783, 5000000000000, 0⟩ ⟨2084074224913, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (1/4 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(5671429734783/5000000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect2Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (11512423582299/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (3/4 : ℝ)^(61/20 : ℝ) ≤ (20792507063/50000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3/4:ℚ)) (y:=(20792507063/50000000000:ℚ)) (p:=(61/20:ℚ)) ⟨3, 2, -1⟩ ⟨20792507063, 12500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (1/2 : ℝ)^(61/20 : ℝ) ≤ (1207420411157/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(1207420411157/10000000000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -1⟩ ⟨1207420411157, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) ≤ (7682960911879/5000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (7682960911879/5000000000000 : ℝ)^(20/61 : ℝ) ≤ (11512423582299/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7682960911879/5000000000000:ℚ)) (y:=(11512423582299/10000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨7682960911879, 5000000000000, 0⟩ ⟨11512423582299, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect2 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(3/4 : ℝ))
    (h2 : (1/4 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (2084074224913/2000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(11512423582299/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(1/4 : ℝ)]) (upper:=![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(1/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(3/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect2Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect2 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(3/4 : ℝ))
    (h2 : (1/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(1870408563397/2500000000000:ℚ), (459525346787/500000000000:ℚ)⟩ : RatInterval),(⟨(358843164669/2000000000000:ℚ), (5095831476637/10000000000000:ℚ)⟩ : RatInterval),(⟨(86056343083/2000000000000:ℚ), (2219361132617/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (1/4 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (3/4 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(2084074224913/2000000000000:ℚ), (11512423582299/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect2 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(1870408563397/2500000000000:ℚ), (459525346787/500000000000:ℚ)⟩ : RatInterval),(⟨(358843164669/2000000000000:ℚ), (5095831476637/10000000000000:ℚ)⟩ : RatInterval),(⟨(86056343083/2000000000000:ℚ), (2219361132617/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(1870408563397/2500000000000:ℚ), (459525346787/500000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/11512423582299:ℚ), (2000000000000/2084074224913:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1870408563397/2500000000000:ℚ), (459525346787/500000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1870408563397/2500000000000 : ℝ)≤(10000000000000/11512423582299 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/11512423582299:ℚ)) (y:=(1870408563397/2500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 11512423582299, -1⟩ ⟨1870408563397, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2000000000000/2084074224913 : ℝ)^(41/20 : ℝ)≤(459525346787/500000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2000000000000/2084074224913:ℚ)) (y:=(459525346787/500000000000:ℚ)) (p:=(41/20:ℚ)) ⟨4000000000000, 2084074224913, -1⟩ ⟨459525346787, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(358843164669/2000000000000:ℚ), (5095831476637/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(3/4 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/11512423582299:ℚ), (1500000000000/2084074224913:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(358843164669/2000000000000:ℚ), (5095831476637/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (358843164669/2000000000000 : ℝ)≤(5000000000000/11512423582299 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/11512423582299:ℚ)) (y:=(358843164669/2000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 11512423582299, -2⟩ ⟨358843164669, 250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1500000000000/2084074224913 : ℝ)^(41/20 : ℝ)≤(5095831476637/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1500000000000/2084074224913:ℚ)) (y:=(5095831476637/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨3000000000000, 2084074224913, -1⟩ ⟨5095831476637, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(86056343083/2000000000000:ℚ), (2219361132617/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/4:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/4 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/11512423582299:ℚ), (1000000000000/2084074224913:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(86056343083/2000000000000:ℚ), (2219361132617/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (86056343083/2000000000000 : ℝ)≤(2500000000000/11512423582299 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/11512423582299:ℚ)) (y:=(86056343083/2000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 11512423582299, -3⟩ ⟨86056343083, 62500000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1000000000000/2084074224913 : ℝ)^(41/20 : ℝ)≤(2219361132617/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1000000000000/2084074224913:ℚ)) (y:=(2219361132617/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨4000000000000, 2084074224913, -2⟩ ⟨2219361132617, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect3Lower : (2875539784057/2500000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (299770037289/2500000000000 : ℝ) ≤ (1/2 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(299770037289/2500000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -1⟩ ⟨299770037289, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (518319417643/1250000000000 : ℝ) ≤ (3/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(518319417643/1250000000000:ℚ)) (p:=(153/50:ℚ)) ⟨3, 2, -1⟩ ⟨518319417643, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (153456354903/100000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (2875539784057/2500000000000 : ℝ) ≤ (153456354903/100000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(153456354903/100000000000:ℚ)) (y:=(2875539784057/2500000000000:ℚ)) (p:=(50/153:ℚ)) ⟨153456354903, 100000000000, 0⟩ ⟨2875539784057, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(153456354903/100000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect3 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (2875539784057/2500000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(7168085924367/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(3/4 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(3/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect3Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect3 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (3/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(2875539784057/2500000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect3 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/7168085924367:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(238077095677/500000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (238077095677/500000000000 : ℝ)≤(5000000000000/7168085924367 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/7168085924367:ℚ)) (y:=(238077095677/500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 7168085924367, -1⟩ ⟨238077095677, 125000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2389361974789:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2632532940489/10000000000000 : ℝ)≤(1250000000000/2389361974789 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2389361974789:ℚ)) (y:=(2632532940489/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2389361974789, -1⟩ ⟨2632532940489, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2389361974789:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2632532940489/10000000000000 : ℝ)≤(1250000000000/2389361974789 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2389361974789:ℚ)) (y:=(2632532940489/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2389361974789, -1⟩ ⟨2632532940489, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect4Lower : (5600183532267/5000000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (518319417643/1250000000000 : ℝ) ≤ (3/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(518319417643/1250000000000:ℚ)) (p:=(153/50:ℚ)) ⟨3, 2, -1⟩ ⟨518319417643, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1768319417643/1250000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (5600183532267/5000000000000 : ℝ) ≤ (1768319417643/1250000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1768319417643/1250000000000:ℚ)) (y:=(5600183532267/5000000000000:ℚ)) (p:=(50/153:ℚ)) ⟨1768319417643, 1250000000000, 0⟩ ⟨5600183532267, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1768319417643/1250000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect4Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (12795144513637/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1/2 : ℝ)^(61/20 : ℝ) ≤ (1207420411157/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(1207420411157/10000000000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -1⟩ ⟨1207420411157, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) ≤ (21207420411159/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (21207420411159/10000000000000 : ℝ)^(20/61 : ℝ) ≤ (12795144513637/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(21207420411159/10000000000000:ℚ)) (y:=(12795144513637/10000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨21207420411159, 20000000000000, 1⟩ ⟨12795144513637, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect4 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (5600183532267/5000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(12795144513637/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect4Lower.trans bracket.1,bracket.2.trans pairNormRect4Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect4 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(1663730983451/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (14953829161/78125000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (0 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(5600183532267/5000000000000:ℚ), (12795144513637/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect4 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(1663730983451/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (14953829161/78125000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/12795144513637:ℚ), (5000000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (3009240526003/5000000000000 : ℝ)≤(10000000000000/12795144513637 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/12795144513637:ℚ)) (y:=(3009240526003/5000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 12795144513637, -1⟩ ⟨3009240526003, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(7926361501439/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5600183532267:ℚ)) (y:=(7926361501439/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -1⟩ ⟨7926361501439, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(1663730983451/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(7500000000000/12795144513637:ℚ), (5000000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1663730983451/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1663730983451/5000000000000 : ℝ)≤(7500000000000/12795144513637 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7500000000000/12795144513637:ℚ)) (y:=(1663730983451/5000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨15000000000000, 12795144513637, -1⟩ ⟨1663730983451, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(7926361501439/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5600183532267:ℚ)) (y:=(7926361501439/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -1⟩ ⟨7926361501439, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (14953829161/78125000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (2500000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (14953829161/78125000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(14953829161/78125000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/5600183532267:ℚ)) (y:=(14953829161/78125000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -2⟩ ⟨14953829161, 9765625000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect5Lower : (5188510126011/5000000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (299770037289/2500000000000 : ℝ) ≤ (1/2 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(299770037289/2500000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -1⟩ ⟨299770037289, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (2799770037289/2500000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (5188510126011/5000000000000 : ℝ) ≤ (2799770037289/2500000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2799770037289/2500000000000:ℚ)) (y:=(5188510126011/5000000000000:ℚ)) (p:=(50/153:ℚ)) ⟨2799770037289, 2500000000000, 0⟩ ⟨5188510126011, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(2799770037289/2500000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect5 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (5188510126011/5000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(12795144513637/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect5Lower.trans bracket.1,bracket.2.trans pairNormRect4Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect5 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(3009240526003/5000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(1443328231507/10000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (0 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(5188510126011/5000000000000:ℚ), (12795144513637/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect5 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(3009240526003/5000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(1443328231507/10000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(3009240526003/5000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/12795144513637:ℚ), (5000000000000/5188510126011:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(3009240526003/5000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (3009240526003/5000000000000 : ℝ)≤(10000000000000/12795144513637 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/12795144513637:ℚ)) (y:=(3009240526003/5000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 12795144513637, -1⟩ ⟨3009240526003, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5188510126011 : ℝ)^(41/20 : ℝ)≤(4634693752713/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5188510126011:ℚ)) (y:=(4634693752713/5000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5188510126011, -1⟩ ⟨4634693752713, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(1443328231507/10000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/12795144513637:ℚ), (5000000000000/5188510126011:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1443328231507/10000000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1443328231507/10000000000000 : ℝ)≤(5000000000000/12795144513637 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/12795144513637:ℚ)) (y:=(1443328231507/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 12795144513637, -2⟩ ⟨1443328231507, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5188510126011 : ℝ)^(41/20 : ℝ)≤(4634693752713/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5188510126011:ℚ)) (y:=(4634693752713/5000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5188510126011, -1⟩ ⟨4634693752713, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (2500000000000/5188510126011:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/5188510126011 : ℝ)^(41/20 : ℝ)≤(1119204767297/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/5188510126011:ℚ)) (y:=(1119204767297/5000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5188510126011, -2⟩ ⟨1119204767297, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect6Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ) ≤ (6676774714329/5000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (3/4 : ℝ)^(61/20 : ℝ) ≤ (20792507063/50000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3/4:ℚ)) (y:=(20792507063/50000000000:ℚ)) (p:=(61/20:ℚ)) ⟨3, 2, -1⟩ ⟨20792507063, 12500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) ≤ (12079250706301/5000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (12079250706301/5000000000000 : ℝ)^(20/61 : ℝ) ≤ (6676774714329/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(12079250706301/5000000000000:ℚ)) (y:=(6676774714329/5000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨12079250706301, 10000000000000, 1⟩ ⟨6676774714329, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect6 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(3/4 : ℝ)) :
    (2875539784057/2500000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(6676774714329/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(3/4 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(1/2 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(3/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect0Lower.trans bracket.1,bracket.2.trans pairNormRect6Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect6 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(3/4 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(5511512037429/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(3047171956877/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(1321748935183/10000000000000:ℚ), (1040442026259/2500000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (1/2 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(3/4 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (3/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(2875539784057/2500000000000:ℚ), (6676774714329/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect6 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(5511512037429/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(3047171956877/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(1321748935183/10000000000000:ℚ), (1040442026259/2500000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(5511512037429/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/6676774714329:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(5511512037429/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5511512037429/10000000000000 : ℝ)≤(5000000000000/6676774714329 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/6676774714329:ℚ)) (y:=(5511512037429/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 6676774714329, -1⟩ ⟨5511512037429, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(3047171956877/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2225591571443:ℚ), (2500000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(3047171956877/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (3047171956877/10000000000000 : ℝ)≤(1250000000000/2225591571443 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2225591571443:ℚ)) (y:=(3047171956877/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2225591571443, -1⟩ ⟨3047171956877, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(7505891591909/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/2875539784057:ℚ)) (y:=(7505891591909/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 2875539784057, -1⟩ ⟨7505891591909, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(1321748935183/10000000000000:ℚ), (1040442026259/2500000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(3/4 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(2500000000000/6676774714329:ℚ), (1875000000000/2875539784057:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1321748935183/10000000000000:ℚ), (1040442026259/2500000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1321748935183/10000000000000 : ℝ)≤(2500000000000/6676774714329 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2500000000000/6676774714329:ℚ)) (y:=(1321748935183/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 6676774714329, -2⟩ ⟨1321748935183, 1250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1875000000000/2875539784057 : ℝ)^(41/20 : ℝ)≤(1040442026259/2500000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1875000000000/2875539784057:ℚ)) (y:=(1040442026259/2500000000000:ℚ)) (p:=(41/20:ℚ)) ⟨3750000000000, 2875539784057, -1⟩ ⟨1040442026259, 625000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect7Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ) ≤ (629075160579/500000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1/4 : ℝ)^(61/20 : ℝ) ≤ (2277912577/156250000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/4:ℚ)) (y:=(2277912577/156250000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -2⟩ ⟨2277912577, 1220703125, -7⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/4 : ℝ)^(61/20 : ℝ) ≤ (2014578640493/1000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (2014578640493/1000000000000 : ℝ)^(20/61 : ℝ) ≤ (629075160579/500000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2014578640493/1000000000000:ℚ)) (y:=(629075160579/500000000000:ℚ)) (p:=(20/61:ℚ)) ⟨2014578640493, 2000000000000, 1⟩ ⟨629075160579, 500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/4 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1/4 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect7 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/4 : ℝ)) :
    (5600183532267/5000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(629075160579/500000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1/4 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/4 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect4Lower.trans bracket.1,bracket.2.trans pairNormRect7Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect7 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/4 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(6230902885641/10000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(1722452242707/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (462222298981/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (0 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/4 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1/4 : ℝ)=(1/4 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(5600183532267/5000000000000:ℚ), (629075160579/500000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect7 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(6230902885641/10000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(1722452242707/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (462222298981/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(6230902885641/10000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(500000000000/629075160579:ℚ), (5000000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(6230902885641/10000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (6230902885641/10000000000000 : ℝ)≤(500000000000/629075160579 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(500000000000/629075160579:ℚ)) (y:=(6230902885641/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨1000000000000, 629075160579, -1⟩ ⟨6230902885641, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(7926361501439/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5600183532267:ℚ)) (y:=(7926361501439/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -1⟩ ⟨7926361501439, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(1722452242707/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(125000000000/209691720193:ℚ), (5000000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1722452242707/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1722452242707/5000000000000 : ℝ)≤(125000000000/209691720193 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(125000000000/209691720193:ℚ)) (y:=(1722452242707/5000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨250000000000, 209691720193, -1⟩ ⟨1722452242707, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(7926361501439/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5600183532267:ℚ)) (y:=(7926361501439/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -1⟩ ⟨7926361501439, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (462222298981/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/4:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/4 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1250000000000/5600183532267:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (462222298981/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/5600183532267 : ℝ)^(41/20 : ℝ)≤(462222298981/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/5600183532267:ℚ)) (y:=(462222298981/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5600183532267, -3⟩ ⟨462222298981, 312500000000, -5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP153D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232977401150, 10232977401153), (10467701303804, 10467701303807), (10704158040262, 10704158040265),
  (10942334252950, 10942334252953), (11182216882906, 11182216882909), (11423793158860, 11423793158863), (11667050586859, 11667050586862),
  (11911976940412, 11911976940415), (12158560251118, 12158560251121), (12406788799741, 12406788799744), (12656651107715, 12656651107718),
  (12908135929050, 12908135929053), (13161232242612, 13161232242615), (13415929244750, 13415929244753), (13672216342267, 13672216342270),
  (13930083145700, 13930083145703), (14189519462894, 14189519462897), (14450515292857, 14450515292860), (14713060819882, 14713060819885),
  (14977146407916, 14977146407919), (15242762595166, 15242762595169), (15509900088926, 15509900088929), (15778549760622, 15778549760625),
  (16048702641054, 16048702641057), (16320349915826, 16320349915829), (16593482920963, 16593482920966), (16868093138695, 16868093138698),
  (17144172193405, 17144172193408), (17421711847736, 17421711847739), (17700703998839, 17700703998842), (17981140674770, 17981140674773),
  (18263014031009, 18263014031012), (18546316347119, 18546316347122), (18831040023520, 18831040023523), (19117177578380, 19117177578383),
  (19404721644615, 19404721644618), (19693664966997, 19693664967000), (19984000399364, 19984000399367), (20275720901923, 20275720901926),
  (20568819538648, 20568819538651), (20863289474763, 20863289474766), (21159123974313, 21159123974316), (21456316397815, 21456316397818),
  (21754860199983, 21754860199986), (22054748927533, 22054748927536), (22355976217054, 22355976217057), (22658535792945, 22658535792948),
  (22962421465431, 22962421465434), (23267627128621, 23267627128624), (23574146758645, 23574146758648), (23881974411836, 23881974411839),
  (24191104222977, 24191104222980), (24501530403591, 24501530403594), (24813247240295, 24813247240298), (25126249093189, 25126249093192),
  (25440530394307, 25440530394310), (25756085646102, 25756085646105), (26072909419980, 26072909419983), (26390996354878, 26390996354881),
  (26710341155879, 26710341155882), (27030938592869, 27030938592872), (27352783499228, 27352783499231), (27675870770565, 27675870770568),
  (28000195363480, 28000195363483)
]

def supportGrid310SharedP153D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP153D50N64[i.val]!⟩

theorem supportGridValid310SharedP153D50N64 : supportGrid310SharedP153D50N64.Valid (153/103:ℚ) (153/103:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p93_supportWords : Array ℕ := #[836854453353758822514446956643172140519737773092046372998395551145182638068635789495424880204307212945074698032587124030685956494517152502455122754150723190442048360065154363021372419789201683127489256955845313959762891576630163347803606439000978581990353860772381365610339579211128263009811080492927513126577054564799494266144195926630849814710127032361018957494952134461836981814069858748476868013424532685894444,
  940430116668771938602646104679321037685918870167116236007898690166836967634430867384265533193920423773282129602125341113677663538656133159684643471500168339009818715664668356685361897186164043938799345863883698081168040323494154282974973552265616003179822249045821122310101144569361310335462442626416858608672591585317950465720502087041425787255392632524526142189081356867838719985029467059476956372343137898852072,
  607412053407939513245800457975548494052229548914907479512994199429143861228047169895243997672597279846565426890062676397036217728020258847130691913423863257888753424347081461882275734873491890209154712302937447338977716174196940379809692948536973394317813362642153445687849949667128253139706873242606040853830749044400502076398037732276198164738419557284947803159278932827833617898666696854774206373528460866696952,
  545242055907346674007908353917747085495174146384846873604053182795775515442439971762291743719202211569961667549547370963069999719200695341667013569758246610868132764726554473509547039248281055053927664220277488252903005271912406671936259300765802794306360392225615930606267842421697509274840234948944581971133126511849408186748898556016252371646845666807208045011155563601420324155730552328760957966297109340913211,
  1051238665691455891549587274227815156677726396838594171478843744624670857288406485267156230424234069502673704589104648319799606537630941241693770939046420366751908170051452593246449457511506750708158446379122826745757384361073988480974215742807908697229117154365028616577654188821697770157907034095268896252292672914340003561044642942806995661841458837064011479302474851021023479382684503745212413022800523643122550,
  899391903225689357726887169044350558424251364268461688647576867938075809192707454190612249215546603118695896365809358979683394541316631570268054515459128785850672029263893587485118029442747871267196667813122698351572330567760502633022039957354484328910589397063145342972636165642493872843579722090736916010161513295105355659451149054002667693397665611298898666628543544028795823725003319513801945494042055124498739,
  880015260936166156299054470099146801204873065551773968366137825744569146075298309935261277543295444746755161188236186995925830343355990301485896786611441278100054635359241964297817169864108353259581150303482373911302145263333487927763999578262193321166109844274824760632038890098992556866855277778253700490726472116216726665561597752818110268401384221351173043167898614370559394853479232631993483932521668060653565,
  247465158170322372742954992675218821915648156276050900630367842792962714524530]

private def p93_model : ClippedChartReplay 64 115 22 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p93_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1259821928569/2000000000000:ℚ),(641360465669/1250000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7044133589039/10000000000000:ℚ),(1158550273639/2500000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2059590203229/2500000000000:ℚ),(2156609026221/5000000000000:ℚ),(14962173111/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4322929546849/5000000000000:ℚ),(31098594359/100000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7236978184171/10000000000000:ℚ),(641360465669/1250000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3484879957633/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7557963102969/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p93_tree : ScopedClippedTree 115 22 :=
  .split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178021990873109533082941964632383484569021526546708868674339783739942396610391437515464071249293646921311838877428446601901766473501295619310523240720540818671964389895036566086203969382640901308745907934943778142090721035052639143716438168793216 (-1830170719480617/500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3144233677066618862706606375776248921621435278897044401490216468558717180040203678882520297628054339642970567817198491891409696221173981266332326515807303257412144752185322190783973227119112173972114173101214646078051379128504296147609501884285184 (-452678152884338733/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178754612911991267746364137195985991127476172127021801681908827037017014488920416094126988818460900252724513044411933288396912925712070125636647241534975393297651083086042719107686937229984499699450950877970170806822869508988071692693407060267137 (-228824081785212813/62500000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3103954467960621479115441582233718909248217407436668512537449282753053761711306691928321091819416954237800845435714574363135642192535144407289710406191235294875634385582807657817690841093724706220919478711017938529611402369770943418008424581497093 (-6982486233227883/1953125000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3111794594305530941061840112515921566891253404412490198641447745547586668736680652191841275209749397266921401691144150839078325269127975433775461046631445389678939883420022418742571092673329819873029682822245460063656479976710219145387376072261895 (-35840628890671467/10000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3169549913879096381720026306349593288766376517872742883849328783598823472511533006328299625050166247429204395517329963897218961070391725230813941777834356139002853304539726804164071237748490699207425035282757774904129005980201533449255518211645569 (-182529181495229469/50000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3155244939166059261944109678223098609106110755786132367160937963204525687717070017428767187706738883339465334594915541487134696015754814634266074005498477403992434874413097816276541190310598098989895685702513447028158520282376922421739863788814597 (-56782930359184262481/15625000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2995765022144548018009927623884916114959190087520253200661853110346763219273084621061489593128031500478512426206878627244244782417549352305590133794233528901064775744074971619575757170942519514509053409335234081782543077278712125039198163396264197 (-456715754332168581/125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3163576284589834612286528078751676730791612455385115090071050892757109691894081137997885371975909455400935027836172116161541373407291141295887438860109373632481276377396598210835849917265278222296193756099899142145581645847941634356479058120343818 (-455462923765517061/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3158578243115351615947982146094427963165457457385103208905733645802182355931474670747564528099095119521624051655681374445479743012477780708703430306236646373138275527089141682146217812189143410185505129097484540671802934115951049959695328223273227 (-1818973402086168689019/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1569005650150636311529421023747413562566638198271813746339801953285690007136643013057799744943078711675705503498675336466104956864086650257883092705756230467299166324853839843360885293523170358055178935442292929540276526802763010781091249630310670 (-456934306908107514933/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2455876633489/2500000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2717010345781613969182863788071859324578229580690913562410375393077736885160730769596848666764266026879528993873908413292630889751246692527117119004491352863617365688840441635323122130501185524633888284583093430746170660024225035961757306448375937 (-182671637059798252191/50000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3155715424887547710908202915894711164496911188026171858956633987159539673942978503216638578082964288852409249829929787883702039169663839742705842452116280780805994801521795469484264600804680788937448708398512573468053290864457061071401637803745547 (-56791397215279793457/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1265632377985264497118213373001699127724531162481263536803059792501526022261876337644408717874978139424452118509261388737720725285473193110012706523697510346641996125320746689906877123066215378620517294573506748760875669079907982998353955134677262 (-1821622457520754843299/500000000000000000000:ℚ) true))))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2278993634978149074138353137434078766047912895583892984874848438326813606482194626340988692495817773552715934990081601361845766890008310232132213567091396855852134563993846686800120163871396348181211690521769390235459141348419202495859038276354313 (-28396609264843893/7812500000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2938955336414676304599403135026229125189896113385485088555743536167066261331065077662328848588700368160168606066469987800765629093353872973898307290155793385074472513298305160748400046572381283464663306692180521142779624000134710643222217283404042 (-181167563482472271/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2827442536577096481683856878167375024135150788521658891871188135600769344552801752263439163200194905509537786232370253424738627131699815809442320809584279921392287572757148592065526221182528786684921729044278308036764222824563320404111071007764609 (-227163451116088551/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1798910556966018513795695699932509895043877558285724901176244429426883604236775315256235298693650372716412274847998701734042428652242281936197064870055898184022428197851212298414139535538246384212718164423737924463039647625091210768615364692369679 (-457155723477873727203/125000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2420943133680167675587865421801643865542296659547853986230581634150231674220959119613220360227144168799895217591221932708023700645628321281812233549450024838111453832971078592307303750297333562166184581903244945058126349161763429107666935179968777 (-91141129977336279/25000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1740503621310158312001623083514159349217114363484347075898797037345478048456871232270965101901606504187010445419517133833830291636171578604072180354168059409246988296575369592169679482607895300894617928434824694645776329373975077637852670873633033 (-887288022321958701/250000000000000000:ℚ) true)))))

private theorem p93_cap_checked : ∀ j,ClippedCapPowers.Valid (p93_model.capPower j) (p93_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p93_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤115) (j : Fin n) :
    Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p93_supportThrough32 : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p93_supportThrough64 : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p93_supportThrough96 : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p93_model.core.support (p93_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p93_supportThrough115 : ∀ j : Fin 19,((p93_model.core.support (p93_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 19,((p93_model.core.support (p93_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p93_support_checked : ∀ j,((p93_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p93_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p93_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p93_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p93_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p93_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p93_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h115 : j.val<115
  · let offset : Fin 19 := ⟨j.val-96,by omega⟩
    have atIndex : p93_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p93_supportThrough115 offset
    rwa [atIndex] at valid
  omega

private def p93_packedTree0 : ScopedClippedTree 115 22 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178021990873109533082941964632383484569021526546708868674339783739942396610391437515464071249293646921311838877428446601901766473501295619310523240720540818671964389895036566086203969382640901308745907934943778142090721035052639143716438168793216 (-1830170719480617/500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3144233677066618862706606375776248921621435278897044401490216468558717180040203678882520297628054339642970567817198491891409696221173981266332326515807303257412144752185322190783973227119112173972114173101214646078051379128504296147609501884285184 (-452678152884338733/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178754612911991267746364137195985991127476172127021801681908827037017014488920416094126988818460900252724513044411933288396912925712070125636647241534975393297651083086042719107686937229984499699450950877970170806822869508988071692693407060267137 (-228824081785212813/62500000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3103954467960621479115441582233718909248217407436668512537449282753053761711306691928321091819416954237800845435714574363135642192535144407289710406191235294875634385582807657817690841093724706220919478711017938529611402369770943418008424581497093 (-6982486233227883/1953125000000000:ℚ) true))

private theorem p93_packedTree0OK : p93_packedTree0.check p93_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def p93_packedTree1 : ScopedClippedTree 115 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3111794594305530941061840112515921566891253404412490198641447745547586668736680652191841275209749397266921401691144150839078325269127975433775461046631445389678939883420022418742571092673329819873029682822245460063656479976710219145387376072261895 (-35840628890671467/10000000000000000:ℚ) true)

private theorem p93_packedTree1OK : p93_packedTree1.check p93_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def p93_packedTree2 : ScopedClippedTree 115 22 :=
  .split 1 true p93_packedTree0 p93_packedTree1

private theorem p93_packedTree2OK : p93_packedTree2.check p93_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree0OK,p93_packedTree1OK⟩

private def p93_packedTree3 : ScopedClippedTree 115 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3169549913879096381720026306349593288766376517872742883849328783598823472511533006328299625050166247429204395517329963897218961070391725230813941777834356139002853304539726804164071237748490699207425035282757774904129005980201533449255518211645569 (-182529181495229469/50000000000000000:ℚ) true)

private theorem p93_packedTree3OK : p93_packedTree3.check p93_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def p93_packedTree4 : ScopedClippedTree 115 22 :=
  .split 0 true p93_packedTree2 p93_packedTree3

private theorem p93_packedTree4OK : p93_packedTree4.check p93_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree2OK,p93_packedTree3OK⟩

private def p93_packedTree5 : ScopedClippedTree 115 22 :=
  .split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3155244939166059261944109678223098609106110755786132367160937963204525687717070017428767187706738883339465334594915541487134696015754814634266074005498477403992434874413097816276541190310598098989895685702513447028158520282376922421739863788814597 (-56782930359184262481/15625000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2995765022144548018009927623884916114959190087520253200661853110346763219273084621061489593128031500478512426206878627244244782417549352305590133794233528901064775744074971619575757170942519514509053409335234081782543077278712125039198163396264197 (-456715754332168581/125000000000000000:ℚ) true))

private theorem p93_packedTree5OK : p93_packedTree5.check p93_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def p93_packedTree6 : ScopedClippedTree 115 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3163576284589834612286528078751676730791612455385115090071050892757109691894081137997885371975909455400935027836172116161541373407291141295887438860109373632481276377396598210835849917265278222296193756099899142145581645847941634356479058120343818 (-455462923765517061/125000000000000000:ℚ) true)

private theorem p93_packedTree6OK : p93_packedTree6.check p93_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def p93_packedTree7 : ScopedClippedTree 115 22 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3158578243115351615947982146094427963165457457385103208905733645802182355931474670747564528099095119521624051655681374445479743012477780708703430306236646373138275527089141682146217812189143410185505129097484540671802934115951049959695328223273227 (-1818973402086168689019/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1569005650150636311529421023747413562566638198271813746339801953285690007136643013057799744943078711675705503498675336466104956864086650257883092705756230467299166324853839843360885293523170358055178935442292929540276526802763010781091249630310670 (-456934306908107514933/125000000000000000000:ℚ) true))

private theorem p93_packedTree7OK : p93_packedTree7.check p93_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def p93_packedTree8 : ScopedClippedTree 115 22 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2455876633489/2500000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2717010345781613969182863788071859324578229580690913562410375393077736885160730769596848666764266026879528993873908413292630889751246692527117119004491352863617365688840441635323122130501185524633888284583093430746170660024225035961757306448375937 (-182671637059798252191/50000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3155715424887547710908202915894711164496911188026171858956633987159539673942978503216638578082964288852409249829929787883702039169663839742705842452116280780805994801521795469484264600804680788937448708398512573468053290864457061071401637803745547 (-56791397215279793457/15625000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1265632377985264497118213373001699127724531162481263536803059792501526022261876337644408717874978139424452118509261388737720725285473193110012706523697510346641996125320746689906877123066215378620517294573506748760875669079907982998353955134677262 (-1821622457520754843299/500000000000000000000:ℚ) true)))

private theorem p93_packedTree8OK : p93_packedTree8.check p93_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def p93_packedTree9 : ScopedClippedTree 115 22 :=
  .split 2 true p93_packedTree7 p93_packedTree8

private theorem p93_packedTree9OK : p93_packedTree9.check p93_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree7OK,p93_packedTree8OK⟩

private def p93_packedTree10 : ScopedClippedTree 115 22 :=
  .split 0 false p93_packedTree6 p93_packedTree9

private theorem p93_packedTree10OK : p93_packedTree10.check p93_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree6OK,p93_packedTree9OK⟩

private def p93_packedTree11 : ScopedClippedTree 115 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2278993634978149074138353137434078766047912895583892984874848438326813606482194626340988692495817773552715934990081601361845766890008310232132213567091396855852134563993846686800120163871396348181211690521769390235459141348419202495859038276354313 (-28396609264843893/7812500000000000:ℚ) true)

private theorem p93_packedTree11OK : p93_packedTree11.check p93_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def p93_packedTree12 : ScopedClippedTree 115 22 :=
  .split 1 true p93_packedTree10 p93_packedTree11

private theorem p93_packedTree12OK : p93_packedTree12.check p93_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree10OK,p93_packedTree11OK⟩

private def p93_packedTree13 : ScopedClippedTree 115 22 :=
  .split 2 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2938955336414676304599403135026229125189896113385485088555743536167066261331065077662328848588700368160168606066469987800765629093353872973898307290155793385074472513298305160748400046572381283464663306692180521142779624000134710643222217283404042 (-181167563482472271/50000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2827442536577096481683856878167375024135150788521658891871188135600769344552801752263439163200194905509537786232370253424738627131699815809442320809584279921392287572757148592065526221182528786684921729044278308036764222824563320404111071007764609 (-227163451116088551/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1798910556966018513795695699932509895043877558285724901176244429426883604236775315256235298693650372716412274847998701734042428652242281936197064870055898184022428197851212298414139535538246384212718164423737924463039647625091210768615364692369679 (-457155723477873727203/125000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2420943133680167675587865421801643865542296659547853986230581634150231674220959119613220360227144168799895217591221932708023700645628321281812233549450024838111453832971078592307303750297333562166184581903244945058126349161763429107666935179968777 (-91141129977336279/25000000000000000:ℚ) true))

private theorem p93_packedTree13OK : p93_packedTree13.check p93_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def p93_packedTree14 : ScopedClippedTree 115 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1740503621310158312001623083514159349217114363484347075898797037345478048456871232270965101901606504187010445419517133833830291636171578604072180354168059409246988296575369592169679482607895300894617928434824694645776329373975077637852670873633033 (-887288022321958701/250000000000000000:ℚ) true)

private theorem p93_packedTree14OK : p93_packedTree14.check p93_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def p93_packedTree15 : ScopedClippedTree 115 22 :=
  .split 1 true p93_packedTree13 p93_packedTree14

private theorem p93_packedTree15OK : p93_packedTree15.check p93_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree13OK,p93_packedTree14OK⟩

private def p93_packedTree16 : ScopedClippedTree 115 22 :=
  .split 2 true p93_packedTree12 p93_packedTree15

private theorem p93_packedTree16OK : p93_packedTree16.check p93_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree12OK,p93_packedTree15OK⟩

private def p93_packedTree17 : ScopedClippedTree 115 22 :=
  .split 0 true p93_packedTree5 p93_packedTree16

private theorem p93_packedTree17OK : p93_packedTree17.check p93_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree5OK,p93_packedTree16OK⟩

private def p93_packedTree18 : ScopedClippedTree 115 22 :=
  .split 2 false p93_packedTree4 p93_packedTree17

private theorem p93_packedTree18OK : p93_packedTree18.check p93_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p93_packedTree4OK,p93_packedTree17OK⟩

private theorem p93_tree_checked : p93_tree.check p93_model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  rw [show p93_tree=p93_packedTree18 from rfl]
  exact p93_packedTree18OK

private theorem p93_numeric300PositiveNoncyclic61d20To153d50SharedTbeGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p93_model.core.parameters p X p93_model.core.orders p93_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p93_model.core.signs i (p93_model.core.orders i 0))
    (bank : p93_tree.BanksSound p93_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains X p93_model.core.orders p93_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p93_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p93_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p93_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p93_cap_checked,fun j => Fin.elim0 j⟩ ranges p93_tree bank p93_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTbeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p93_model.core.parameters.k:ℝ) (p93_model.core.parameters.A:ℝ)
      (p93_model.core.parameters.d:ℝ) (pairOrbitRow P) p93_model.core.orders p93_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).Contains (pairOrbitRow P) p93_model.core.orders p93_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p93_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p93_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p93_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p93_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p93_model.core.parameters.firstTail:ℝ)+(p93_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p93_model.core.signs i (p93_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p93_numeric300PositiveNoncyclic61d20To153d50SharedTbeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · constructor
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · constructor
              · intro region
                simp only [RatioRanges.Contains] at region
                have pair0 (r : Fin 3) : (![(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(8640745612633/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(86056343083/2000000000000:ℚ), (2219361132617/10000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 1) := by
                  fin_cases r
                  · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                      orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
                    have ranges := region 0
                    rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 0).loM=(3/4:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 0).hiM=(1:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 0).loS=(1/2:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 0).hiS=(1:ℚ) by decide +kernel] at ranges
                    simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                    have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                    have t := bracket 2 (1/2 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                    have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect0 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 1
                    rw [show e 1=1 by rw [he]; rfl] at magnitude
                    have orientation : if false then P 0 1≤0 else 0≤P 0 1 := by
                      simpa only [show p93_model.core.signs 0 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                        orderedOrbit_pair_orientation ordered 0 1
                    exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
                  · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                      orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
                    have ranges := region 1
                    rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 1).loM=(0:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 1).hiM=(1/2:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 1).loS=(0:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 1).hiS=(1/2:ℚ) by decide +kernel] at ranges
                    simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                    have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                    have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                    have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect1 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 0
                    rw [show e 0=1 by rw [he]; rfl] at magnitude
                    have orientation : if false then P 1 1≤0 else 0≤P 1 1 := by
                      simpa only [show p93_model.core.signs 1 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                        orderedOrbit_pair_orientation ordered 1 1
                    exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
                  · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                      orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
                    have ranges := region 2
                    rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 2).loM=(1/2:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 2).hiM=(3/4:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 2).loS=(1/4:ℚ) by decide +kernel,
                      show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true).bisect 2 false false) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
                    simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                    have m := bracket 1 (1/2 : ℝ) (3/4 : ℝ) ranges.1 ranges.2.1
                    have t := bracket 2 (1/4 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                    have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect2 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 2
                    rw [show e 2=1 by rw [he]; rfl] at magnitude
                    have orientation : if false then P 2 1≤0 else 0≤P 2 1 := by
                      simpa only [show p93_model.core.signs 2 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                        orderedOrbit_pair_orientation ordered 2 1
                    exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
                have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 1 hα hβ pair0
                have level0 : (⟨(-71153223103/2500000000000:ℚ), (4819911602641/5000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 1) :=
                  RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
                have endpoint0 : signedCoordinatePower (1/(p-1)) (4819911602641/5000000000000 : ℝ)≤(2455876633489/2500000000000 : ℝ) := by
                  rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(4819911602641/5000000000000 : ℝ))]
                  exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(4819911602641/5000000000000 : ℝ)) (by norm_num : (4819911602641/5000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(4819911602641/5000000000000:ℚ)) (y:=(2455876633489/2500000000000:ℚ)) (p:=(50/103:ℚ)) ⟨4819911602641, 2500000000000, -1⟩ ⟨2455876633489, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
                have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 1
                  (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2455876633489/2500000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2455876633489/2500000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 1-(fun t => (2455876633489/2500000000000:ℚ)*rowForm 0 t)) := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                      dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                      dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · exact fun _ j => Fin.elim0 j
      · constructor
        · constructor
          · constructor
            · exact fun _ j => Fin.elim0 j
            · constructor
              · exact fun _ j => Fin.elim0 j
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                    dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p94_supportWords : Array ℕ := #[1166449914161346744836531772956625917014946632550670686089643129701796748893759309799366424723670352537512774406775326026709385577980014566560317909850226559090438109168242912170703943987722393216886866500147452581963238520497242454371100845968214763009811439280808628410694617059893361092648195362403992516619291285381882135639610893498133943152824633812247948566227059647856349168107145528304775802911550277020909,
  613967984221538433010057133027691661565660690989058785837476997710546220985145690538669472124943235607578307557590818481740687375263417718770099731991608688400228958254830560848428871249956604981809818663802935249159263810114257301468646848105126769639003367125401723669041193772163361695555048458951311381218687541373222764350732689354067174141334116423958097631575877244622800772548778686698990524321831708934013,
  672597247416204824674717513619556331416853926148162531137920031530804530649879285452656401669628961803506222820117015639301817138496888921513308786070983275026722746600469501631952723374883725755195281357680528598886137038959374356843576409810146774593775275435926834760767324293146059060810502196581006527404058195791376721660418626445797622081496356392161368727278513416884688194227398356182892582654051324740370,
  840611748310613478830694060881457673234852696459246208500530361235624935013762874853518624630601336773347731684560233052436056583811841673462057234599705461467429776480742103715934716191961973217629796985803050169761701369584625056075445368015517306792872958744718687521326523547758776588311168782814844063042399890191995410515487911234633200501943682518245158458424402452324178870289036778750615680203850508689916,
  628138484039469487372845758831655207809573468956201786883404446884591077642794769952146699865252451787302518901446056335863539506420457542792970681649005240774954023536458560799761456133001126058919330758695743184086453928752688157418957921178587405545284906668798408728032932159510888533811791809587069661397972798745026176009292142606390387403951712989199446915155110367659893068887549860863550463599560815795342,
  814773016176180836611631874227609013495529403300077155435184910965283091786125749930346911982225400329843425397332963354219241806058921392416050243630009830409025116137162862738495304170795567700800458519065312062293351726686385462432312324510308580925907525386754331737899492114747105728413165371667848806959429655715607151557398482323677727405187677065486271568049049786699781060521654873960672568382942873663899,
  409191346715247306786879954393535628729793814595423304425421821611387949491638220930529884377868771311259217320066970111276535750823579139986380421956443111930679198870026136284939520674005391000386398947877503286854878549529427416438436255432890811143319983507229136591448748600601804]

private def p94_model : ClippedChartReplay 64 107 22 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p94_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8875237488127/10000000000000:ℚ),(31098594359/100000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7958220621173/10000000000000:ℚ),(2156609026221/5000000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8247490328897/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(37706561409/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3484879957633/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7236978184171/10000000000000:ℚ),(641360465669/1250000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1259821928569/2000000000000:ℚ),(641360465669/1250000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7044133589039/10000000000000:ℚ),(1158550273639/2500000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3603460262441/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(14962173111/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4322929546849/5000000000000:ℚ),(31098594359/100000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p94_tree : ScopedClippedTree 107 22 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179281203723668624855390903269233048766143844785714564742168098464496312168636271005253765859760212210159302409082866886445965266238279119134263668781979814210826075300566046454010140226138741986297690970704905778130661590818809459686673058693376 (-915447974549866239/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3167362570722729608454458704547220814525815925873802265279964198781301151495406230008799893383513447839880735422327823547155435699287929789856752178417856747024497980379061243743022535617515373703714663215551567940697676415330450659390163091030272 (-11400200936116058199/3125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3161366905729521141062896022326388694128178833104366701387377455600899342514204881524779580730717021741062484371364753963373244299116304925730063618819333781517485994077197135928546439502716388790169481590054491894934619283667513396920653948530817 (-11378620752838791939/3125000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2402440018755279128175391038118309613545063927459660333920187128460291210317782452380018583605637669611678009669901200252433611738159186504279000874324999603997777654579528764633698642570659310644690686984431105556774511483599965095712799196774662 (-366044794188161369031/100000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2883577580737334514599567684190903677846803933386846289834557924541856569445110400073191422670292831095094152630901356525580675701481201318855407552898574185886198158358022319819274573965907407456132069618696335519676885545792502703931250390401286 (-228665606073859952721/62500000000000000000:ℚ) true)))))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2819611292235786895759164906576477946565518829906280055480397695975520036031258227933740118636829475201561936563424542018838591802820128096341645164584753971874914431397813873421391847754346711114259959706744012285414492889785162196277131372724490 (-457693051146086223/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2766582396736290233910931174371752817240863259911224768806481554527993081207563387122972656085821841233390110971115406171093973483827367916501840519615650754820029213496069401929647308603807444168723269823287168866098038339627689309833397293027596 (-913837355021644893/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173072943676549681886829037274885412325505715561723360916184136191454082521544561968067893552145477297489254740697907225814747485276160372910429818092197170691684876453025132381248056317027573840190612922165927511058377432719547961484715458551937 (-456830152748834169/125000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3122172603409298479161512550366210588432098880511965682208006019365092329438277776122243564818057934433441510635870396652144175562983028481163277875909058690784242146417512062262231493121308476008767694891894973037830807093655993737619287659876481 (-915136431393881823783/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1369856412921353945762971286715389757356840360502537893469997986364920046482366851024992073844968664787618329450852214003131585156436815191860650774378433440048911691033836758006246938024743284698220001678242567154184020003535353702052179980468496 (-912749075016941302773/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1197022234182118271024156731204617945938972620179957934747535100098204105549508202144331258665498689180348063270150379543419324258317933341518644069331959605322772331688263495240565413041436257788441757680766641780656610264231655595867379248070931 (-1818254476138077712077/500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2770849587363225168628268638080553457538534253473638225223802544087081950812108727273113995508738598263919557899239977579393050548389391601585985964506159293524030152487784426012572217243330472837372078175252834444610691447570172893009905247219841 (-36565854810763413309/10000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1400955589438472282743358328203880658568451294223321180872715183697551455131391534082153061098163074949969608362959212953275158739733516706209431629056817799926777801563013296182930626889409839981523879120435816793743901410760431923578964218884368 (-182970835835865800313/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1312022796272065147583301641515674932038295837530539861473731215175394241621653350622683663632757824013658358711132527177503291175533533481109129027884088842446746731142523208863453181284485336689541115096333157904742042925756169375264728404939027 (-1822286973580288534593/500000000000000000000:ℚ) true))))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2386052149080702625703053753209898923484927637634328643607437932932249010925143924418416378261566266212563375457021227022548516883514078722836967717175749979020828871398135567761977619802816489756875538605246933607040834205969824494931800576557333 (-455927908173876759/125000000000000000:ℚ) true)))

private theorem p94_cap_checked : ∀ j,ClippedCapPowers.Valid (p94_model.capPower j) (p94_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p94_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤107) (j : Fin n) :
    Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p94_supportThrough32 : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p94_supportThrough64 : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p94_supportThrough96 : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p94_model.core.support (p94_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p94_supportThrough107 : ∀ j : Fin 11,((p94_model.core.support (p94_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 11,((p94_model.core.support (p94_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p94_support_checked : ∀ j,((p94_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p94_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p94_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p94_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p94_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p94_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p94_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h107 : j.val<107
  · let offset : Fin 11 := ⟨j.val-96,by omega⟩
    have atIndex : p94_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p94_supportThrough107 offset
    rwa [atIndex] at valid
  omega

private def p94_packedTree0 : ScopedClippedTree 107 22 :=
  .split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179281203723668624855390903269233048766143844785714564742168098464496312168636271005253765859760212210159302409082866886445965266238279119134263668781979814210826075300566046454010140226138741986297690970704905778130661590818809459686673058693376 (-915447974549866239/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3167362570722729608454458704547220814525815925873802265279964198781301151495406230008799893383513447839880735422327823547155435699287929789856752178417856747024497980379061243743022535617515373703714663215551567940697676415330450659390163091030272 (-11400200936116058199/3125000000000000000:ℚ) true))

private theorem p94_packedTree0OK : p94_packedTree0.check p94_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def p94_packedTree1 : ScopedClippedTree 107 22 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3161366905729521141062896022326388694128178833104366701387377455600899342514204881524779580730717021741062484371364753963373244299116304925730063618819333781517485994077197135928546439502716388790169481590054491894934619283667513396920653948530817 (-11378620752838791939/3125000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2402440018755279128175391038118309613545063927459660333920187128460291210317782452380018583605637669611678009669901200252433611738159186504279000874324999603997777654579528764633698642570659310644690686984431105556774511483599965095712799196774662 (-366044794188161369031/100000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2883577580737334514599567684190903677846803933386846289834557924541856569445110400073191422670292831095094152630901356525580675701481201318855407552898574185886198158358022319819274573965907407456132069618696335519676885545792502703931250390401286 (-228665606073859952721/62500000000000000000:ℚ) true)))

private theorem p94_packedTree1OK : p94_packedTree1.check p94_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p94_packedTree2 : ScopedClippedTree 107 22 :=
  .split 0 false p94_packedTree0 p94_packedTree1

private theorem p94_packedTree2OK : p94_packedTree2.check p94_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree0OK,p94_packedTree1OK⟩

private def p94_packedTree3 : ScopedClippedTree 107 22 :=
  .split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2819611292235786895759164906576477946565518829906280055480397695975520036031258227933740118636829475201561936563424542018838591802820128096341645164584753971874914431397813873421391847754346711114259959706744012285414492889785162196277131372724490 (-457693051146086223/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2766582396736290233910931174371752817240863259911224768806481554527993081207563387122972656085821841233390110971115406171093973483827367916501840519615650754820029213496069401929647308603807444168723269823287168866098038339627689309833397293027596 (-913837355021644893/250000000000000000:ℚ) true))

private theorem p94_packedTree3OK : p94_packedTree3.check p94_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def p94_packedTree4 : ScopedClippedTree 107 22 :=
  .split 2 true p94_packedTree2 p94_packedTree3

private theorem p94_packedTree4OK : p94_packedTree4.check p94_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree2OK,p94_packedTree3OK⟩

private def p94_packedTree5 : ScopedClippedTree 107 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173072943676549681886829037274885412325505715561723360916184136191454082521544561968067893552145477297489254740697907225814747485276160372910429818092197170691684876453025132381248056317027573840190612922165927511058377432719547961484715458551937 (-456830152748834169/125000000000000000:ℚ) true)

private theorem p94_packedTree5OK : p94_packedTree5.check p94_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def p94_packedTree6 : ScopedClippedTree 107 22 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3122172603409298479161512550366210588432098880511965682208006019365092329438277776122243564818057934433441510635870396652144175562983028481163277875909058690784242146417512062262231493121308476008767694891894973037830807093655993737619287659876481 (-915136431393881823783/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1369856412921353945762971286715389757356840360502537893469997986364920046482366851024992073844968664787618329450852214003131585156436815191860650774378433440048911691033836758006246938024743284698220001678242567154184020003535353702052179980468496 (-912749075016941302773/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1197022234182118271024156731204617945938972620179957934747535100098204105549508202144331258665498689180348063270150379543419324258317933341518644069331959605322772331688263495240565413041436257788441757680766641780656610264231655595867379248070931 (-1818254476138077712077/500000000000000000000:ℚ) true)))

private theorem p94_packedTree6OK : p94_packedTree6.check p94_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def p94_packedTree7 : ScopedClippedTree 107 22 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2770849587363225168628268638080553457538534253473638225223802544087081950812108727273113995508738598263919557899239977579393050548389391601585985964506159293524030152487784426012572217243330472837372078175252834444610691447570172893009905247219841 (-36565854810763413309/10000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1400955589438472282743358328203880658568451294223321180872715183697551455131391534082153061098163074949969608362959212953275158739733516706209431629056817799926777801563013296182930626889409839981523879120435816793743901410760431923578964218884368 (-182970835835865800313/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1312022796272065147583301641515674932038295837530539861473731215175394241621653350622683663632757824013658358711132527177503291175533533481109129027884088842446746731142523208863453181284485336689541115096333157904742042925756169375264728404939027 (-1822286973580288534593/500000000000000000000:ℚ) true)))

private theorem p94_packedTree7OK : p94_packedTree7.check p94_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def p94_packedTree8 : ScopedClippedTree 107 22 :=
  .split 1 true p94_packedTree6 p94_packedTree7

private theorem p94_packedTree8OK : p94_packedTree8.check p94_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree6OK,p94_packedTree7OK⟩

private def p94_packedTree9 : ScopedClippedTree 107 22 :=
  .split 0 false p94_packedTree5 p94_packedTree8

private theorem p94_packedTree9OK : p94_packedTree9.check p94_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree5OK,p94_packedTree8OK⟩

private def p94_packedTree10 : ScopedClippedTree 107 22 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2386052149080702625703053753209898923484927637634328643607437932932249010925143924418416378261566266212563375457021227022548516883514078722836967717175749979020828871398135567761977619802816489756875538605246933607040834205969824494931800576557333 (-455927908173876759/125000000000000000:ℚ) true)

private theorem p94_packedTree10OK : p94_packedTree10.check p94_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def p94_packedTree11 : ScopedClippedTree 107 22 :=
  .split 2 true p94_packedTree9 p94_packedTree10

private theorem p94_packedTree11OK : p94_packedTree11.check p94_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree9OK,p94_packedTree10OK⟩

private def p94_packedTree12 : ScopedClippedTree 107 22 :=
  .split 0 true p94_packedTree4 p94_packedTree11

private theorem p94_packedTree12OK : p94_packedTree12.check p94_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p94_packedTree4OK,p94_packedTree11OK⟩

private theorem p94_tree_checked : p94_tree.check p94_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false)=true := by
  rw [show p94_tree=p94_packedTree12 from rfl]
  exact p94_packedTree12OK

private theorem p94_numeric300PositiveNoncyclic61d20To153d50SharedTbfgiGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p94_model.core.parameters p X p94_model.core.orders p94_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p94_model.core.signs i (p94_model.core.orders i 0))
    (bank : p94_tree.BanksSound p94_model p X (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).Contains X p94_model.core.orders p94_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p94_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p94_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p94_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p94_cap_checked,fun j => Fin.elim0 j⟩ ranges p94_tree bank p94_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTbfgiGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p94_model.core.parameters.k:ℝ) (p94_model.core.parameters.A:ℝ)
      (p94_model.core.parameters.d:ℝ) (pairOrbitRow P) p94_model.core.orders p94_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).Contains (pairOrbitRow P) p94_model.core.orders p94_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p94_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p94_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p94_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p94_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p94_model.core.parameters.firstTail:ℝ)+(p94_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p94_model.core.signs i (p94_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p94_numeric300PositiveNoncyclic61d20To153d50SharedTbfgiGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · exact fun _ j => Fin.elim0 j
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p95_supportWords : Array ℕ := #[1112407827197582531275412326439688087282279705868716219196177763157971839085869623425620152655258991388411454118042305267071233075128919339166830883520144048967437722636737974429837299734651988773601625188564446525803880842413986079959036134466805382977022991589432011969052596297350946999759379766858994440737431942475914147505061330488551413331573582108970602089625699097517055135569575710743295477625556538925309,
  686198159130864103525723625265457810168394585355404590115105278728832041484090624144732045968410871831556772337095862397200865864408367374269899105766904984703236528358425078164099101255240091029862893997769152442213197084763570551576956124892928699532756766072706287405528318247194773748695171531418725120298614950074775143122209262991540024194268562939316168531655633850435330228460488575307043207883347654011012,
  613026668352438519039178785855264171244197230669803064167918541246830063120217152479049058830514877014363368338791538083034428327781943571756311699017866940255563261305209671905928217640598791602220447415959631918728583684976755037810947743579623354593873025309748211734523532789807559709046070339803714347455363361338050436653779407709555176429115540365366451920406806098458454729585242235745512421420976231071126,
  693897511296408889768255526706600258012994270810783991394778206145358563885577296720622446614478860856562053118209634546128425946296757856324442759610473610660419881753855113980963968215873839832613492137808069841651548123773905201520253402343028170771399419719093837934035461952531371737676309613603207807126168103799016739080364126510590040270433622515029283180881188799987403593425122180691837059148179376041269,
  716271698526877250962106345665880840548789646425521471578379739307855194455140504648245665311478579642858604036012834710643282191275918596015294854168449817150801828358881630718271611767591523804343289735576818273728729669934980579600535025995003888267653460970746014472497095456435749753454304936463125145430055999487286560919362602875324637707042969604276904831713077279042851414565660158273656969304074516079195,
  1086057294396570033159814187977776118621379064639013904036354627157542885361405669012753220404645509354420681959568512219630789064592672018824514629102450763427700824411062571203297178404405907127729486503071757026910604729764638750056575927585371504968134720007393559429691783283164625854615982261731642233841155179470354917870559863473419035305303896514050404743622541453751318821330046437244655110295979562604823,
  744696290040926353241953438946901645814733906457849464719674043230053634676999536932755731460691597842822523922492994996186625718054337120164533284193387515233216235433015824179126974362919947784256862183681328047209028302820106399449851264596540237060238409335016832358620767551465878301376565678755209089239936192176079872405966325460916398387798264351219478274142065152966482500035041738384370448672460387084361]

private def p95_model : ClippedChartReplay 64 112 17 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p95_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4373149370873/5000000000000:ℚ),(410222220551/1250000000000:ℚ),(37706561409/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3603460262441/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(14962173111/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(37706561409/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2059590203229/2500000000000:ℚ),(2156609026221/5000000000000:ℚ),(14962173111/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(847394076519/1000000000000:ℚ),(410222220551/1250000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3484879957633/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7236978184171/10000000000000:ℚ),(641360465669/1250000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4322929546849/5000000000000:ℚ),(31098594359/100000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7958220621173/10000000000000:ℚ),(2156609026221/5000000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8247490328897/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8875237488127/10000000000000:ℚ),(31098594359/100000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def p95_tree : ScopedClippedTree 112 17 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3176912183220937004608622211126728927210264479349283376802328461762310721939044811429174780219681236449384688115454942259240668916325930786214375487276118689711019336419694793061513917655060138262634530619650841190004604321000299155679053068435712 (-182953161499039467/50000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2921695285242892580313054767549541090347421006064133772925843131190854488000727688739061125994927994403894994560682696777001758256164128519180911616981549836068560395472759223200710665772317261293127272268808662949539084653916123027639434608124033 (-113413712800169540931/31250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1656185015990510203160251597892077241364179608633145990319151155009363293884680510146321413642608892454365792015667295428596057034175276981801726898321507592509588928689652919115182893618097236600438814555371679339230674704837756198587698325815557 (-22732936695032185263/6250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3122096233806497247733111909097884028062543874370514036786116257869795648127327966509135858277672106459904428275211592254938960875354246402508696983943565165256791511211004819551195766530001411327810622518574851689000727752159646127242825371914371 (-112372747983304027419/31250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2417668721842721898044588064262710207860358204062514078905478406365331361609172280270301148732223216968737079645567375708076298515805322312014308574113435394534104353304322475343681254939555046356621662413604930170158764211305605732334253376749825 (-456398302492575719997/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3008024479242573580895044919193118623382689680959315388755705204479486277647642420075351926260714588673966742504778598410377455420737753390122940966846404104377254408392306574845113759752044738017737122887739847667417865772293917671156804254175363 (-453056494323955862853/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1852632431074838578581369773961928907128102958521799424288965454702314363118186579668506555036862596800001490549819381130664676335100825855884114422086745262861230414930126533659426462586555286711018508529767297578799447659052049630741465157419275 (-913616649618123445011/250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2707145617507589679231886744275802817331206877522645048434623762145920920290599056244459968798935594200430719903906155322204586252396487829629175865740639526620585762992453986237765188796683355177994920663939872592843815496929142357811310111432833 (-18293863107393071433/5000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1986886884839725780775904571271637288586457200553081745736510377555933891275401019628211226221961441261547552726207619933682048411183051200767857991556196131699985279930850080424258899112383162223284706778132560375744113192910783804645267454410883 (-45732868978030429779/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 849331723186081751722223680503617063339781096129104614043290225363480153491154829030259358123404387255841965700544095949094101056823919630553915644272892888933021730488642788133038708242565344725606664616848916605012505147792554694051294487847177 (-1827346009671134208909/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2810546178708149825501626077098291386880922813676998040000842694719133553097468910971764411108630056687470849369918551279633703710211592970138181965521066218500686302209997891212688504493953498636511679466195202640032137278677465653101531357028616 (-1826729523621127224609/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2309096724745493172109734218305138237906576532538942266979583727319147069677307823271531641521597790242573517424803875776739378348919407759105699582926621424292580478725726352874542115013777321099833333150929022531808890951453681672258447764451459 (-228848641191280703919/62500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2612825928228150744880969317861194909129743734540149180365976092111811452646134963559373281089943281938082354383894220194373818404784913860005241816975821528908926902982948400332334031000266006739614157072756482873518516528965208618773784434376974 (-910721340849417249/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2413687448381527691013562012358663957132252144032159960452051357029291955268058413239161329894985031650154490689704772183644901182810154846587741861825425117088009678452671379737686724287207087076270015151292193287555633313212654381231835514994960 (-11433763122365067/3125000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2431760007530730896723264726534022221367166076591395799739567316520577569445627378825193937840199178642514515840776609989938803052263622085518198158086186603727123187560611534789441391728937971128361360080385818227677039234462633991436489692156034 (-228754356865298592843/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2308898768067016602527876799588966543650016459274266390763434476963046199779354292362208148143237468629009758467628540452198491379934121560004712257866682560143783530379457410454020843928137878926606272871959940140856237372194776514775079277101324 (-227509881416175351/62500000000000000:ℚ) true))))

private theorem p95_cap_checked : ∀ j,ClippedCapPowers.Valid (p95_model.capPower j) (p95_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p95_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤112) (j : Fin n) :
    Fin 112 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p95_supportThrough32 : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p95_supportThrough64 : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p95_supportThrough96 : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p95_model.core.support (p95_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p95_supportThrough112 : ∀ j : Fin 16,((p95_model.core.support (p95_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 16,((p95_model.core.support (p95_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p95_support_checked : ∀ j,((p95_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p95_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p95_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p95_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p95_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p95_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p95_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h112 : j.val<112
  · let offset : Fin 16 := ⟨j.val-96,by omega⟩
    have atIndex : p95_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p95_supportThrough112 offset
    rwa [atIndex] at valid
  omega

private def p95_packedTree0 : ScopedClippedTree 112 17 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3176912183220937004608622211126728927210264479349283376802328461762310721939044811429174780219681236449384688115454942259240668916325930786214375487276118689711019336419694793061513917655060138262634530619650841190004604321000299155679053068435712 (-182953161499039467/50000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2921695285242892580313054767549541090347421006064133772925843131190854488000727688739061125994927994403894994560682696777001758256164128519180911616981549836068560395472759223200710665772317261293127272268808662949539084653916123027639434608124033 (-113413712800169540931/31250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1656185015990510203160251597892077241364179608633145990319151155009363293884680510146321413642608892454365792015667295428596057034175276981801726898321507592509588928689652919115182893618097236600438814555371679339230674704837756198587698325815557 (-22732936695032185263/6250000000000000000:ℚ) true)))

private theorem p95_packedTree0OK : p95_packedTree0.check p95_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def p95_packedTree1 : ScopedClippedTree 112 17 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3122096233806497247733111909097884028062543874370514036786116257869795648127327966509135858277672106459904428275211592254938960875354246402508696983943565165256791511211004819551195766530001411327810622518574851689000727752159646127242825371914371 (-112372747983304027419/31250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2417668721842721898044588064262710207860358204062514078905478406365331361609172280270301148732223216968737079645567375708076298515805322312014308574113435394534104353304322475343681254939555046356621662413604930170158764211305605732334253376749825 (-456398302492575719997/125000000000000000000:ℚ) true))

private theorem p95_packedTree1OK : p95_packedTree1.check p95_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def p95_packedTree2 : ScopedClippedTree 112 17 :=
  .split 1 true p95_packedTree0 p95_packedTree1

private theorem p95_packedTree2OK : p95_packedTree2.check p95_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p95_packedTree0OK,p95_packedTree1OK⟩

private def p95_packedTree3 : ScopedClippedTree 112 17 :=
  .split 2 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3008024479242573580895044919193118623382689680959315388755705204479486277647642420075351926260714588673966742504778598410377455420737753390122940966846404104377254408392306574845113759752044738017737122887739847667417865772293917671156804254175363 (-453056494323955862853/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1852632431074838578581369773961928907128102958521799424288965454702314363118186579668506555036862596800001490549819381130664676335100825855884114422086745262861230414930126533659426462586555286711018508529767297578799447659052049630741465157419275 (-913616649618123445011/250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2707145617507589679231886744275802817331206877522645048434623762145920920290599056244459968798935594200430719903906155322204586252396487829629175865740639526620585762992453986237765188796683355177994920663939872592843815496929142357811310111432833 (-18293863107393071433/5000000000000000000:ℚ) true))

private theorem p95_packedTree3OK : p95_packedTree3.check p95_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def p95_packedTree4 : ScopedClippedTree 112 17 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1986886884839725780775904571271637288586457200553081745736510377555933891275401019628211226221961441261547552726207619933682048411183051200767857991556196131699985279930850080424258899112383162223284706778132560375744113192910783804645267454410883 (-45732868978030429779/12500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 849331723186081751722223680503617063339781096129104614043290225363480153491154829030259358123404387255841965700544095949094101056823919630553915644272892888933021730488642788133038708242565344725606664616848916605012505147792554694051294487847177 (-1827346009671134208909/500000000000000000000:ℚ) true))

private theorem p95_packedTree4OK : p95_packedTree4.check p95_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def p95_packedTree5 : ScopedClippedTree 112 17 :=
  .split 0 false p95_packedTree3 p95_packedTree4

private theorem p95_packedTree5OK : p95_packedTree5.check p95_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p95_packedTree3OK,p95_packedTree4OK⟩

private def p95_packedTree6 : ScopedClippedTree 112 17 :=
  .split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2810546178708149825501626077098291386880922813676998040000842694719133553097468910971764411108630056687470849369918551279633703710211592970138181965521066218500686302209997891212688504493953498636511679466195202640032137278677465653101531357028616 (-1826729523621127224609/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2309096724745493172109734218305138237906576532538942266979583727319147069677307823271531641521597790242573517424803875776739378348919407759105699582926621424292580478725726352874542115013777321099833333150929022531808890951453681672258447764451459 (-228848641191280703919/62500000000000000000:ℚ) true))

private theorem p95_packedTree6OK : p95_packedTree6.check p95_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def p95_packedTree7 : ScopedClippedTree 112 17 :=
  .split 1 true p95_packedTree5 p95_packedTree6

private theorem p95_packedTree7OK : p95_packedTree7.check p95_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p95_packedTree5OK,p95_packedTree6OK⟩

private def p95_packedTree8 : ScopedClippedTree 112 17 :=
  .split 0 true p95_packedTree2 p95_packedTree7

private theorem p95_packedTree8OK : p95_packedTree8.check p95_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p95_packedTree2OK,p95_packedTree7OK⟩

private def p95_packedTree9 : ScopedClippedTree 112 17 :=
  .split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2612825928228150744880969317861194909129743734540149180365976092111811452646134963559373281089943281938082354383894220194373818404784913860005241816975821528908926902982948400332334031000266006739614157072756482873518516528965208618773784434376974 (-910721340849417249/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2413687448381527691013562012358663957132252144032159960452051357029291955268058413239161329894985031650154490689704772183644901182810154846587741861825425117088009678452671379737686724287207087076270015151292193287555633313212654381231835514994960 (-11433763122365067/3125000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2431760007530730896723264726534022221367166076591395799739567316520577569445627378825193937840199178642514515840776609989938803052263622085518198158086186603727123187560611534789441391728937971128361360080385818227677039234462633991436489692156034 (-228754356865298592843/62500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2308898768067016602527876799588966543650016459274266390763434476963046199779354292362208148143237468629009758467628540452198491379934121560004712257866682560143783530379457410454020843928137878926606272871959940140856237372194776514775079277101324 (-227509881416175351/62500000000000000:ℚ) true)))

private theorem p95_packedTree9OK : p95_packedTree9.check p95_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def p95_packedTree10 : ScopedClippedTree 112 17 :=
  .split 2 true p95_packedTree8 p95_packedTree9

private theorem p95_packedTree10OK : p95_packedTree10.check p95_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p95_packedTree8OK,p95_packedTree9OK⟩

private theorem p95_tree_checked : p95_tree.check p95_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  rw [show p95_tree=p95_packedTree10 from rfl]
  exact p95_packedTree10OK

private theorem p95_numeric300PositiveNoncyclic61d20To153d50SharedTbfgjcGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p95_model.core.parameters p X p95_model.core.orders p95_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p95_model.core.signs i (p95_model.core.orders i 0))
    (bank : p95_tree.BanksSound p95_model p X ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false))
    (ranges : ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).Contains X p95_model.core.orders p95_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p95_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p95_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p95_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p95_cap_checked,fun j => Fin.elim0 j⟩ ranges p95_tree bank p95_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTbfgjcGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p95_model.core.parameters.k:ℝ) (p95_model.core.parameters.A:ℝ)
      (p95_model.core.parameters.d:ℝ) (pairOrbitRow P) p95_model.core.orders p95_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).Contains (pairOrbitRow P) p95_model.core.orders p95_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p95_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p95_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p95_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p95_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p95_model.core.parameters.firstTail:ℝ)+(p95_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p95_model.core.signs i (p95_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p95_numeric300PositiveNoncyclic61d20To153d50SharedTbfgjcGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
      · constructor
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · exact fun _ j => Fin.elim0 j
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · constructor
        · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect8Lower : (5188510126011/5000000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (299770037289/2500000000000 : ℝ) ≤ (1/2 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(299770037289/2500000000000:ℚ)) (p:=(153/50:ℚ)) ⟨1, 1, -1⟩ ⟨299770037289, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (2799770037289/2500000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (5188510126011/5000000000000 : ℝ) ≤ (2799770037289/2500000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2799770037289/2500000000000:ℚ)) (y:=(5188510126011/5000000000000:ℚ)) (p:=(50/153:ℚ)) ⟨2799770037289, 2500000000000, 0⟩ ⟨5188510126011, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (1/2 : ℝ)^(153/50 : ℝ) + (0 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(2799770037289/2500000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect8Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (11512423582299/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (3/4 : ℝ)^(61/20 : ℝ) ≤ (20792507063/50000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3/4:ℚ)) (y:=(20792507063/50000000000:ℚ)) (p:=(61/20:ℚ)) ⟨3, 2, -1⟩ ⟨20792507063, 12500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (1/2 : ℝ)^(61/20 : ℝ) ≤ (1207420411157/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(1207420411157/10000000000000:ℚ)) (p:=(61/20:ℚ)) ⟨1, 1, -1⟩ ⟨1207420411157, 625000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ) ≤ (7682960911879/5000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (7682960911879/5000000000000 : ℝ)^(20/61 : ℝ) ≤ (11512423582299/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(7682960911879/5000000000000:ℚ)) (y:=(11512423582299/10000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨7682960911879, 5000000000000, 0⟩ ⟨11512423582299, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (3/4 : ℝ)^(61/20 : ℝ) + (1/2 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect8 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (1/2 : ℝ)≤|x 1| ∧ |x 1|≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (5188510126011/5000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(11512423582299/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(1/2 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(3/4 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(1/2 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h1.1
      · change |(0 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(3/4 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1/2 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect8Lower.trans bracket.1,bracket.2.trans pairNormRect8Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect8 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (1/2 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(3/4 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(1870408563397/2500000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(358843164669/2000000000000:ℚ), (321223008627/625000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (1/2 : ℝ) (0 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (3/4 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(5188510126011/5000000000000:ℚ), (11512423582299/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect8 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(1870408563397/2500000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval),(⟨(358843164669/2000000000000:ℚ), (321223008627/625000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(1870408563397/2500000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/11512423582299:ℚ), (5000000000000/5188510126011:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(1870408563397/2500000000000:ℚ), (4634693752713/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1870408563397/2500000000000 : ℝ)≤(10000000000000/11512423582299 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/11512423582299:ℚ)) (y:=(1870408563397/2500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 11512423582299, -1⟩ ⟨1870408563397, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5188510126011 : ℝ)^(41/20 : ℝ)≤(4634693752713/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5188510126011:ℚ)) (y:=(4634693752713/5000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5188510126011, -1⟩ ⟨4634693752713, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(358843164669/2000000000000:ℚ), (321223008627/625000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (3/4:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(3/4 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/11512423582299:ℚ), (1250000000000/1729503375337:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(358843164669/2000000000000:ℚ), (321223008627/625000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (358843164669/2000000000000 : ℝ)≤(5000000000000/11512423582299 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/11512423582299:ℚ)) (y:=(358843164669/2000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨20000000000000, 11512423582299, -2⟩ ⟨358843164669, 250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/1729503375337 : ℝ)^(41/20 : ℝ)≤(321223008627/625000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/1729503375337:ℚ)) (y:=(321223008627/625000000000:ℚ)) (p:=(41/20:ℚ)) ⟨2500000000000, 1729503375337, -1⟩ ⟨321223008627, 312500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (2500000000000/5188510126011:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(103/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/5188510126011 : ℝ)^(41/20 : ℝ)≤(1119204767297/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/5188510126011:ℚ)) (y:=(1119204767297/5000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨10000000000000, 5188510126011, -2⟩ ⟨1119204767297, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect9Lower : (3045474014529/2500000000000 : ℝ) ≤ lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (518319417643/1250000000000 : ℝ) ≤ (3/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(518319417643/1250000000000:ℚ)) (p:=(153/50:ℚ)) ⟨3, 2, -1⟩ ⟨518319417643, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (518319417643/1250000000000 : ℝ) ≤ (3/4 : ℝ)^(153/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3/4:ℚ)) (y:=(518319417643/1250000000000:ℚ)) (p:=(153/50:ℚ)) ⟨3, 2, -1⟩ ⟨518319417643, 312500000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1143319417643/625000000000 : ℝ) ≤ (1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (3045474014529/2500000000000 : ℝ) ≤ (1143319417643/625000000000 : ℝ)^(50/153 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1143319417643/625000000000:ℚ)) (y:=(3045474014529/2500000000000:ℚ)) (p:=(50/153:ℚ)) ⟨1143319417643, 625000000000, 0⟩ ⟨3045474014529, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (153/50 : ℝ) (![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ) + (3/4 : ℝ)^(153/50 : ℝ))^(50/153 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1143319417643/625000000000 : ℝ)) mass (by norm_num : 0≤(50/153 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect9Upper : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (7168085924367/5000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(61/20 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(20/61 : ℝ) ≤ (7168085924367/5000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(7168085924367/5000000000000:ℚ)) (p:=(20/61:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨7168085924367, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (61/20 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ))^(20/61 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ) + (1 : ℝ)^(61/20 : ℝ)) mass (by norm_num : 0≤(20/61 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect9 {p : ℝ} (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (3/4 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (3045474014529/2500000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(7168085924367/5000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(61/20 : ℝ)) (b:=(153/50 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(3/4 : ℝ),(3/4 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(3/4 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h1.1
      · change |(3/4 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(3/4 : ℝ))]
        exact h2.1)
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect9Lower.trans bracket.1,bracket.2.trans pairNormRect9Upper⟩

theorem pairGradient300PositiveNoncyclic61d20To153d50SharedRect9 {p : ℝ} (band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (3/4 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (3/4 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(238077095677/500000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (61/20 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(153/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (3/4 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (3/4 : ℝ) (3/4 : ℝ)=(3/4 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(3045474014529/2500000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect9 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(238077095677/500000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(238077095677/500000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/7168085924367:ℚ), (2500000000000/3045474014529:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(238077095677/500000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (238077095677/500000000000 : ℝ)≤(5000000000000/7168085924367 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/7168085924367:ℚ)) (y:=(238077095677/500000000000:ℚ)) (p:=(103/50:ℚ)) ⟨10000000000000, 7168085924367, -1⟩ ⟨238077095677, 125000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3045474014529 : ℝ)^(41/20 : ℝ)≤(6672436914561/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/3045474014529:ℚ)) (y:=(6672436914561/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 3045474014529, -1⟩ ⟨6672436914561, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2389361974789:ℚ), (2500000000000/3045474014529:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2632532940489/10000000000000 : ℝ)≤(1250000000000/2389361974789 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2389361974789:ℚ)) (y:=(2632532940489/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2389361974789, -1⟩ ⟨2632532940489, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3045474014529 : ℝ)^(41/20 : ℝ)≤(6672436914561/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/3045474014529:ℚ)) (y:=(6672436914561/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 3045474014529, -1⟩ ⟨6672436914561, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(3/4:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (3/4 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(1250000000000/2389361974789:ℚ), (2500000000000/3045474014529:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2632532940489/10000000000000 : ℝ)≤(1250000000000/2389361974789 : ℝ)^(103/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1250000000000/2389361974789:ℚ)) (y:=(2632532940489/10000000000000:ℚ)) (p:=(103/50:ℚ)) ⟨2500000000000, 2389361974789, -1⟩ ⟨2632532940489, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2500000000000/3045474014529 : ℝ)^(41/20 : ℝ)≤(6672436914561/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(2500000000000/3045474014529:ℚ)) (y:=(6672436914561/10000000000000:ℚ)) (p:=(41/20:ℚ)) ⟨5000000000000, 3045474014529, -1⟩ ⟨6672436914561, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p97_supportWords : Array ℕ := #[930161481339552809366365726572750220492599450151791777222437668087250904442436312424698643383649894242041475083795718328377406876541664301024152453426584787653273367742744867997381720139843534725521804819778391045779233756217501449262862005922134841899227175950048090602280887540496260311813901480005975367141375582338879254359765481337978030146680317788366496194666472532404379606625320420508073913399942340013293,
  1145447369806801736519006936854282784085367171632961541158648089982277910894841335223337537201765576060229106283911014576791887013088980390335044444653379069971861894726841703597816883582145136733011389393205575549054152304682797486661061305490631334240175038960035159142621097549125526567204335615937660432576673707110273180868377084421465519187783527314072211520254658985464301065043006960072670365962403689177341,
  817560844629004751159984417264182088020863443426722599467053412977920644523135746478865577378328237786782195535631276926377444353246038857681366608839379703003258329759024391691747805852575836171228738865906025273948954893570174541986161160594378614675708602657721425904343784868525953733405633717049448491291408325311202431319944178939963064670550294650288463922374132120809588502854490164695663523588320901568798,
  1044121810257018359442098988824864530216533197673184320815940622968760496596074917987751676940713366390444730921639898189565470212669621227878572816760739721467615637936013382889920565686878652752262209997200057750189292416294955759003199386546663003351272449672988811353457163271541862439233493695127239756784077938030664404487269312966642558579301761055625723937606814860098002354397236267417939835299786720819611,
  540949159350588524447131283091621362299195955786106094753118696832596558491367680561166796758205526260206919361067202639334019584604436184910916065391754248903272543708036501245164716531282994118121725438209072812607377203593026708760836448214631899864504985357024232730089338031584919753976356006442615125755970895200084715996748335242815789111215436585951214832379850634106980716394275236694682122170423297860227,
  820441942231072055810789138431821130136842516859121672747038095670850664666669119595298142595207409313316025345129841602053494425000838079029482420059132358965504352851915498556407225209917838993473563290448096119833327929991299599766081017488382836638400003560240151286730929628133151135230652477637083687136523016931154149248427450384521136701386211606006315949846815946549641800914151098331020056308174209709120,
  5051106587575153905030401683518369053518625922695867989673958927876029021458503304819755949570308057883485298673895088743558512219730603012340515613148020839183645485563242325604771296307179249692902617117432698424237097771399804444036285021417756811474456039]

private def p97_model : ClippedChartReplay 64 106 17 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p97_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8875237488127/10000000000000:ℚ),(31098594359/100000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(37706561409/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7044133589039/10000000000000:ℚ),(1158550273639/2500000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1259821928569/2000000000000:ℚ),(641360465669/1250000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(847394076519/1000000000000:ℚ),(410222220551/1250000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3484879957633/5000000000000:ℚ),(1336164585119/2500000000000:ℚ),(133542477919/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7958220621173/10000000000000:ℚ),(2156609026221/5000000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7557963102969/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p97_tree : ScopedClippedTree 106 17 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2541118439627068912679393667830211635832251113821647764886235990323350428484019244366832638032862579429967069249622295616790718764751222737836480515215362297425461161356742433086950375069546888562564846447089130211283946053598811440854658725531904 (-1830682263131395572699/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1832012429942961894407979198691002905663924600456957923302196097905747966182980311664071218058212611050334796115731881132456611606253353416063519866754899852075643927921964074704981349315401948745081980651183551542728950057427432543676635999150336 (-1825398236017919462721/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1340020877233129302625848047109620340315062099778452036096413353935763550437172393430707617734309887489776502653912424107812918816865547108889099822011884998754163184196372168261143457608566309098001210620996748317935900205058564638036346348306688 (-182503577123691278289/50000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2268259173618467298599739985335129541192268739851233723242694587552018135180919621594067251635571649050190020247534160404942953028271802798821164692086523499902618490203515644517954019509216638288710602566203430967304710541464745723980617930555655 (-455905627666666360797/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 974218007376743353662032845552068348715864344317222443715295791712748464680954015573349731840450571344819993885609118334526985787088012843631056248760262766298927365455574365501386171428139615497780142932639527979401992733365758617721252566941960 (-3654973185114384676407/1000000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1744822072298046524954052068354286590759883935062864261104737902314325556833527702060519891058256613520514979041574151575579975097371394113735245050432842548098370919438378852891935561087764467174888716132499735116303427767300531566979605166477576 (-914635743498456151917/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 742954023775897423273383772269385298863759579229925473511105520583662206319515538762796900575014373617778497395859685693724449818211978646862172197615031144126224297146399429107141036705979402561184422183999594704865902844568217993184937466384648 (-1820437876564086439863/500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2224320579029250773183466246913318651626711441849037196389172669310216286854241747959846338139419454779464243373594317528596763935005855457251435275373478255803110817821556014521101391614093889235466631458016670248066012916143401420231581965746432 (-909718728232010489001/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1580685615119355550196708627017833081078239275213361376422567824386928440176505124322234529866442229921162731556533562948066077164065313194875222892645075920402003597252972308951249186460492246527680257862716387090953191701564581793835168794882304 (-1823238276108714273/500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2353053656374400117157325821679958871786870391448578889457557244304552560500787631796712260452601880191250857552770225002662001156200310525775507374394150207802365625701296205607988414461348028660447576705628424075080073949153945335214796974915840 (-910693066006803891/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2005443969006430476875980209582095714926854507380657478210051272793694793476980887982651366486568681582008426204374918716110135425001599767226374838720595576358757986470402157017727230891355316006722748909146645329573881238104480966390645729886471 (-28591914933384939009/7812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 951549883936717694123970430288623844685075337812613010130733663118337379943567273335488435063301031778739926041037272551078739614198285623911514023552584192027575007581068427916602158928912145920567851745416934910852548247569097646152360845046024 (-456632411936478169737/125000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1261916939505719154480129690659160239068930295625836380855858770935780585021118261362576905923694323749219429069192857858549673391359202668890971944138605543050169251414896273290493182667581916798378307660694578664185787446761314129958184282108174 (-366011295386661239751/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 822739316970717072813170955184022406375010709198076855532309469532172533871264054203493926403023719173561601797617615777394416620878430587313038670343880679588516143127644819040644871841560946340919141678657593207221297324304690153587411411771662 (-365274358592921764047/100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 571626295359864696382358295728685786839182461873195650230600893351863491335294107890938781238801788062807597346421863336865899825269440114084728870613424808212561513469052552727934968640429812218093748746626177359275207095855712745093668637049102 (-1828628305322944789161/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2226626982708948515062766247958583401206823109203912399550277115415933373105555535942351801291645303208620004937245623791507975296644308820307409622892419795678973902797909098285364180589391432104547765908857969810210842110823687411385446227837184 (-453818482364420877/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1983853407117530417825479697030518064914718217235512777927690900462567738269769412127969392147078041304327687629943711771910641491187847262818031142975968862159031988865038883267818943919007637082623594419573126181082027758793427403289120018596103 (-913152263424586465797/250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1922364285977797445214961524997218805850357409730201235993898219754424786509900262710451555443546561353334482724259103713477722809005514316924578027722730106094895609390528015385938791381589144927169171584418733729683453826309691719812320888701058 (-226438445463057057/62500000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1573026827510702112150583002837964269675365527449144766843679315680522207698992713043466944196237445726191555623700168187903184795394563554524931990962947249092953005858492774608428138325034709540311236658180475890757814961532552137465993117376642 (-890980077670368039/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1188765122512771194325019971692549704370591049864864258952698863975009566580282051045798226663884278776949053698983214572257829443322484135030698363621231061562686678819544193358405345059631498896019053640728805747961268528868381502976454914801934 (-182005834652842663407/50000000000000000000:ℚ) true)))

private theorem p97_cap_checked : ∀ j,ClippedCapPowers.Valid (p97_model.capPower j) (p97_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p97_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤106) (j : Fin n) :
    Fin 106 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p97_supportThrough32 : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p97_supportThrough64 : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p97_supportThrough96 : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p97_model.core.support (p97_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p97_supportThrough106 : ∀ j : Fin 10,((p97_model.core.support (p97_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 10,((p97_model.core.support (p97_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p97_support_checked : ∀ j,((p97_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p97_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p97_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p97_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p97_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p97_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p97_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h106 : j.val<106
  · let offset : Fin 10 := ⟨j.val-96,by omega⟩
    have atIndex : p97_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p97_supportThrough106 offset
    rwa [atIndex] at valid
  omega

private def p97_packedTree0 : ScopedClippedTree 106 17 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2541118439627068912679393667830211635832251113821647764886235990323350428484019244366832638032862579429967069249622295616790718764751222737836480515215362297425461161356742433086950375069546888562564846447089130211283946053598811440854658725531904 (-1830682263131395572699/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1832012429942961894407979198691002905663924600456957923302196097905747966182980311664071218058212611050334796115731881132456611606253353416063519866754899852075643927921964074704981349315401948745081980651183551542728950057427432543676635999150336 (-1825398236017919462721/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1340020877233129302625848047109620340315062099778452036096413353935763550437172393430707617734309887489776502653912424107812918816865547108889099822011884998754163184196372168261143457608566309098001210620996748317935900205058564638036346348306688 (-182503577123691278289/50000000000000000000:ℚ) true)))

private theorem p97_packedTree0OK : p97_packedTree0.check p97_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def p97_packedTree1 : ScopedClippedTree 106 17 :=
  .split 2 false
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2268259173618467298599739985335129541192268739851233723242694587552018135180919621594067251635571649050190020247534160404942953028271802798821164692086523499902618490203515644517954019509216638288710602566203430967304710541464745723980617930555655 (-455905627666666360797/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 974218007376743353662032845552068348715864344317222443715295791712748464680954015573349731840450571344819993885609118334526985787088012843631056248760262766298927365455574365501386171428139615497780142932639527979401992733365758617721252566941960 (-3654973185114384676407/1000000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1744822072298046524954052068354286590759883935062864261104737902314325556833527702060519891058256613520514979041574151575579975097371394113735245050432842548098370919438378852891935561087764467174888716132499735116303427767300531566979605166477576 (-914635743498456151917/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 742954023775897423273383772269385298863759579229925473511105520583662206319515538762796900575014373617778497395859685693724449818211978646862172197615031144126224297146399429107141036705979402561184422183999594704865902844568217993184937466384648 (-1820437876564086439863/500000000000000000000:ℚ) true)))

private theorem p97_packedTree1OK : p97_packedTree1.check p97_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def p97_packedTree2 : ScopedClippedTree 106 17 :=
  .split 0 false p97_packedTree0 p97_packedTree1

private theorem p97_packedTree2OK : p97_packedTree2.check p97_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree0OK,p97_packedTree1OK⟩

private def p97_packedTree3 : ScopedClippedTree 106 17 :=
  .split 2 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2224320579029250773183466246913318651626711441849037196389172669310216286854241747959846338139419454779464243373594317528596763935005855457251435275373478255803110817821556014521101391614093889235466631458016670248066012916143401420231581965746432 (-909718728232010489001/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1580685615119355550196708627017833081078239275213361376422567824386928440176505124322234529866442229921162731556533562948066077164065313194875222892645075920402003597252972308951249186460492246527680257862716387090953191701564581793835168794882304 (-1823238276108714273/500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2353053656374400117157325821679958871786870391448578889457557244304552560500787631796712260452601880191250857552770225002662001156200310525775507374394150207802365625701296205607988414461348028660447576705628424075080073949153945335214796974915840 (-910693066006803891/250000000000000000:ℚ) true))

private theorem p97_packedTree3OK : p97_packedTree3.check p97_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def p97_packedTree4 : ScopedClippedTree 106 17 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2005443969006430476875980209582095714926854507380657478210051272793694793476980887982651366486568681582008426204374918716110135425001599767226374838720595576358757986470402157017727230891355316006722748909146645329573881238104480966390645729886471 (-28591914933384939009/7812500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 951549883936717694123970430288623844685075337812613010130733663118337379943567273335488435063301031778739926041037272551078739614198285623911514023552584192027575007581068427916602158928912145920567851745416934910852548247569097646152360845046024 (-456632411936478169737/125000000000000000000:ℚ) true))

private theorem p97_packedTree4OK : p97_packedTree4.check p97_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def p97_packedTree5 : ScopedClippedTree 106 17 :=
  .split 0 false p97_packedTree3 p97_packedTree4

private theorem p97_packedTree5OK : p97_packedTree5.check p97_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree3OK,p97_packedTree4OK⟩

private def p97_packedTree6 : ScopedClippedTree 106 17 :=
  .split 1 true p97_packedTree2 p97_packedTree5

private theorem p97_packedTree6OK : p97_packedTree6.check p97_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree2OK,p97_packedTree5OK⟩

private def p97_packedTree7 : ScopedClippedTree 106 17 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 1261916939505719154480129690659160239068930295625836380855858770935780585021118261362576905923694323749219429069192857858549673391359202668890971944138605543050169251414896273290493182667581916798378307660694578664185787446761314129958184282108174 (-366011295386661239751/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 822739316970717072813170955184022406375010709198076855532309469532172533871264054203493926403023719173561601797617615777394416620878430587313038670343880679588516143127644819040644871841560946340919141678657593207221297324304690153587411411771662 (-365274358592921764047/100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 571626295359864696382358295728685786839182461873195650230600893351863491335294107890938781238801788062807597346421863336865899825269440114084728870613424808212561513469052552727934968640429812218093748746626177359275207095855712745093668637049102 (-1828628305322944789161/500000000000000000000:ℚ) true))

private theorem p97_packedTree7OK : p97_packedTree7.check p97_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p97_packedTree8 : ScopedClippedTree 106 17 :=
  .split 0 true p97_packedTree6 p97_packedTree7

private theorem p97_packedTree8OK : p97_packedTree8.check p97_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree6OK,p97_packedTree7OK⟩

private def p97_packedTree9 : ScopedClippedTree 106 17 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2226626982708948515062766247958583401206823109203912399550277115415933373105555535942351801291645303208620004937245623791507975296644308820307409622892419795678973902797909098285364180589391432104547765908857969810210842110823687411385446227837184 (-453818482364420877/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1983853407117530417825479697030518064914718217235512777927690900462567738269769412127969392147078041304327687629943711771910641491187847262818031142975968862159031988865038883267818943919007637082623594419573126181082027758793427403289120018596103 (-913152263424586465797/250000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1922364285977797445214961524997218805850357409730201235993898219754424786509900262710451555443546561353334482724259103713477722809005514316924578027722730106094895609390528015385938791381589144927169171584418733729683453826309691719812320888701058 (-226438445463057057/62500000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1573026827510702112150583002837964269675365527449144766843679315680522207698992713043466944196237445726191555623700168187903184795394563554524931990962947249092953005858492774608428138325034709540311236658180475890757814961532552137465993117376642 (-890980077670368039/250000000000000000:ℚ) true))

private theorem p97_packedTree9OK : p97_packedTree9.check p97_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def p97_packedTree10 : ScopedClippedTree 106 17 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1188765122512771194325019971692549704370591049864864258952698863975009566580282051045798226663884278776949053698983214572257829443322484135030698363621231061562686678819544193358405345059631498896019053640728805747961268528868381502976454914801934 (-182005834652842663407/50000000000000000000:ℚ) true)

private theorem p97_packedTree10OK : p97_packedTree10.check p97_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def p97_packedTree11 : ScopedClippedTree 106 17 :=
  .split 0 true p97_packedTree9 p97_packedTree10

private theorem p97_packedTree11OK : p97_packedTree11.check p97_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree9OK,p97_packedTree10OK⟩

private def p97_packedTree12 : ScopedClippedTree 106 17 :=
  .split 2 true p97_packedTree8 p97_packedTree11

private theorem p97_packedTree12OK : p97_packedTree12.check p97_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p97_packedTree8OK,p97_packedTree11OK⟩

private theorem p97_tree_checked : p97_tree.check p97_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  rw [show p97_tree=p97_packedTree12 from rfl]
  exact p97_packedTree12OK

private theorem p97_numeric300PositiveNoncyclic61d20To153d50SharedTbfgjdGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p97_model.core.parameters p X p97_model.core.orders p97_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p97_model.core.signs i (p97_model.core.orders i 0))
    (bank : p97_tree.BanksSound p97_model p X ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true))
    (ranges : ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).Contains X p97_model.core.orders p97_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p97_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p97_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p97_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p97_cap_checked,fun j => Fin.elim0 j⟩ ranges p97_tree bank p97_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTbfgjdGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p97_model.core.parameters.k:ℝ) (p97_model.core.parameters.A:ℝ)
      (p97_model.core.parameters.d:ℝ) (pairOrbitRow P) p97_model.core.orders p97_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).Contains (pairOrbitRow P) p97_model.core.orders p97_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p97_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p97_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p97_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p97_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p97_model.core.parameters.firstTail:ℝ)+(p97_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p97_model.core.signs i (p97_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p97_numeric300PositiveNoncyclic61d20To153d50SharedTbfgjdGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              simp only [RatioRanges.Contains] at region
              have pair0 (r : Fin 3) : (![(⟨(3047171956877/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(6230902885641/10000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 1) := by
                fin_cases r
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
                  have ranges := region 0
                  rw [show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 0).loM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 0).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 0).loS=(1/2:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 0).hiS=(3/4:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (1/2 : ℝ) (3/4 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect6 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 1
                  rw [show e 1=1 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 0 1≤0 else 0≤P 0 1 := by
                    simpa only [show p97_model.core.signs 0 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 0 1
                  exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
                  have ranges := region 1
                  rw [show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 1).loM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 1).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 1).loS=(0:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 1).hiS=(1/4:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (0 : ℝ) (1/4 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect7 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 0
                  rw [show e 0=1 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 1 1≤0 else 0≤P 1 1 := by
                    simpa only [show p97_model.core.signs 1 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 1 1
                  exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
                  have ranges := region 2
                  rw [show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 2).loM=(1/2:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 2).hiM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 2).loS=(0:ℚ) by decide +kernel,
                    show (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (1/2 : ℝ) (3/4 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect8 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 2
                  rw [show e 2=1 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 2 1≤0 else 0≤P 2 1 := by
                    simpa only [show p97_model.core.signs 2 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 2 1
                  exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
              have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 1 hα hβ pair0
              have level0 : (⟨(-276045199561/1000000000000:ℚ), (9245954609029/10000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 1) :=
                RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
              have endpoint0 : signedCoordinatePower (1/(p-1)) (9245954609029/10000000000000 : ℝ)≤(9626573403591/10000000000000 : ℝ) := by
                rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(9245954609029/10000000000000 : ℝ))]
                exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(9245954609029/10000000000000 : ℝ)) (by norm_num : (9245954609029/10000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(9245954609029/10000000000000:ℚ)) (y:=(9626573403591/10000000000000:ℚ)) (p:=(50/103:ℚ)) ⟨9245954609029, 5000000000000, -1⟩ ⟨9626573403591, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
              have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 1
                (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 1-(fun t => (9626573403591/10000000000000:ℚ)*rowForm 0 t)) := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · exact fun _ j => Fin.elim0 j
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
              dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
      · intro region
        simp only [RatioRanges.Contains] at region
        have pair0 (r : Fin 3) : (![(⟨(2632532940489/10000000000000:ℚ), (7505891591909/10000000000000:ℚ)⟩ : RatInterval),(⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1119204767297/5000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 1) := by
          fin_cases r
          · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
              orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
            have ranges := region 0
            rw [show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 0).loM=(1/2:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 0).hiM=(1:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 0).loS=(3/4:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 0).hiS=(1:ℚ) by decide +kernel] at ranges
            simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
            have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
            have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
            have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect3 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 1
            rw [show e 1=1 by rw [he]; rfl] at magnitude
            have orientation : if false then P 0 1≤0 else 0≤P 0 1 := by
              simpa only [show p97_model.core.signs 0 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                orderedOrbit_pair_orientation ordered 0 1
            exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
          · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
              orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
            have ranges := region 1
            rw [show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 1).loM=(3/4:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 1).hiM=(1:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 1).loS=(0:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 1).hiS=(1/2:ℚ) by decide +kernel] at ranges
            simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
            have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
            have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
            have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect4 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 0
            rw [show e 0=1 by rw [he]; rfl] at magnitude
            have orientation : if false then P 1 1≤0 else 0≤P 1 1 := by
              simpa only [show p97_model.core.signs 1 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                orderedOrbit_pair_orientation ordered 1 1
            exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
          · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
              orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
            have ranges := region 2
            rw [show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 2).loM=(1/2:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 2).hiM=(1:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 2).loS=(0:ℚ) by decide +kernel,
              show ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true).bisect 1 false true) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
            simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
            have m := bracket 1 (1/2 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
            have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
            have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect5 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 2
            rw [show e 2=1 by rw [he]; rfl] at magnitude
            have orientation : if false then P 2 1≤0 else 0≤P 2 1 := by
              simpa only [show p97_model.core.signs 2 1=true from rfl,if_true,if_false,Bool.false_eq_true] using
                orderedOrbit_pair_orientation ordered 2 1
            exact pairMinimumGradient_contains_from_magnitude hp 1 false orientation magnitude
        have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 1 hα hβ pair0
        have level0 : (⟨(-2945627783767/10000000000000:ℚ), (9245954609029/10000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 1) :=
          RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
        have endpoint0 : signedCoordinatePower (1/(p-1)) (9245954609029/10000000000000 : ℝ)≤(9626573403591/10000000000000 : ℝ) := by
          rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(9245954609029/10000000000000 : ℝ))]
          exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(9245954609029/10000000000000 : ℝ)) (by norm_num : (9245954609029/10000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(9245954609029/10000000000000:ℚ)) (y:=(9626573403591/10000000000000:ℚ)) (p:=(50/103:ℚ)) ⟨9245954609029, 5000000000000, -1⟩ ⟨9626573403591, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
        have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 0) 1
          (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-9626573403591/10000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 0 1-(fun t => (9626573403591/10000000000000:ℚ)*rowForm 0 t)) := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
        · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
            dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 0))
  · constructor
    · constructor
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p98_supportWords : Array ℕ := #[1033056635044557820813867863822377915416537171448452456310741061294604589347066992381427413619603991076269094603640462610992764675729833109053122661643918321284759582715517584377635214782820426116586966679603242758953517865727066581284813513628856505708402740915763090158615146394852093153594651923717143919317536715276805271583740172944198785416887632432006361891279918704913169107023857061036545151494541556107548,
  615072533621586238709719239100137988601718998654622213252902355566159320372114446434586110330032738334348381614238097445017806663700062894614792356305372348347871297513520965262575837153531927813064819575109945456316984608984742811823782359108828358065170297659317912391739694087661712299829346133920250052273024497797899641798542735347377646668155444940640655994519744534095862709136405596617064383894372652321335,
  1179655290169557671997277322190647507099400151084286132878240579126806901702136674971660936632103610595802044418869977455629728383941165506446969671987738214349478214400092691191250080427401323974085931814687053285353868434533035413542548856375128575708062000332015410498825970046675301655219447994927614914043039893813000020724274963469822071508070694018966292410806134483864113373254140101729552384267599865509925,
  616069506028046876937957581998808552092945149387242388005150213035645993673419609788715333451824292702934574942601271311028308554701995835108253448269870289270129137416648603861589974297955628877103433256468238494867401362837262881717819682258487504762333681914317438709067913615831200014820990699260948173077560438887110423660306465916282063245479475533787189464888504502740128923984811430442814603032884137765556,
  1160870901906859025735433168335298586014435946472506288980542219903955938140846352925062340514354068781099149102382723039949174881534005379043229655652010391732663207546382269952067512387579909893520821029926480484164880131855470484958849464423051700644895469767674282105431138809806293500884934145928706016594134843960388848594077646764719573850931306622871674842933277883468165969898070368991531980163023982891251,
  657084078365596859840254373760847225835773012197464416435163455588963503449130319681939673658045316377886830465815385085279831241995997203838332368324901794339205667058902146834416901139329020400252135531789492327903527369439301063555616790393637323401656388470109484495303397272719647124696282753698187651943949078194721900200955667008358798353764336042496248048820231780232896011310467162780656335779926078104265,
  1785775265496272234035641412288834662666394409959460618898904580205487678688234677862275101530641104444281175421557876628873411050]

private def p98_model : ClippedChartReplay 64 101 16 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p98_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8875237488127/10000000000000:ℚ),(31098594359/100000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1259821928569/2000000000000:ℚ),(641360465669/1250000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7044133589039/10000000000000:ℚ),(1158550273639/2500000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7557963102969/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(558404915021/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2885740536937/5000000000000:ℚ),(1158550273639/2500000000000:ℚ),(245655605019/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def p98_tree : ScopedClippedTree 101 16 :=
  .split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3145374636848719821301513616185395756702317139111670586850191262887590757327580360187765739367245278924284677763058478004501300111744620944194083950906182009022990782934247628404932923016392265681729073918181900359973915410340169477812175606710528 (-452842414131026667/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3112124087987468668068638217793420971346776127034647424759255520576042964509765311564025628248458595003951912568084462951376806047009031101680121344819475070755568858672741641255488302688393616140095664335402648665323614357560042469798893358481667 (-182746140906388599/50000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1642584141926494346267283152089959442172933309577736177768827695827224875613405077022213432890330368493549594159542206093028421182193597611593671992657684083101416005577789575179787701376905248304160033778738314951075641557596417185763782172410117 (-457107435830282718927/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4853662920249/5000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1444365483414569680137527155138305278149847842772694136704276578834308349574565943516719434535269072375891095316035360870963049164629891418414993884992473119123084661594912332490997483537227943104375220937121696309726979262894418801850266367361285 (-1823563650341045717241/500000000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2429695423561950554405682492449149072540139916718862471304713876573573670351905898595953905897812890180475359662980269174621490673345546302086316211325120372257743470545899135248028582218702710487380193406837484792433947807576730039073572839972994 (-455695264417986363/125000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3069723095851383773585226994487359232726974905464369007712168178344236355900036069919914131322030290349414626881677674886037781038998037050254753676949855560370362309104062619851310848299628299872201165838802651893916161492182497237130810833305857 (-905499867682779453/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2711669656924847278967080483913819370000792818423316691592364329405485032111969566378682793536951900799207372961614458923518833175164395935790401606068602652762020334137622603034602157448725208607393266709455452424690533292392086043478138554159233 (-181726093963405707/50000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1534457599449699202453108524385327366918035164432593919536220670939789695403369052282047340121120708430184281899002434594250115554183124603398706761700257008079845102930862128130569173071186983326631683745814429384991828767566312586549227514560772 (-182129182238749793961/50000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1712817009554517531717117759758509707228598591791681185988931924310404752292909790692659156224296891769360803463554348771621897895321689805554479391166595774687269623395571734777217502451658796585810527679325891553684674236953978833083890380898570 (-445155424817074407/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2492145910891930038668878135151865186118179986359441873146986059119910324272345726369885149618380143102589572572937035983592133813051512026394037134073267021866087811270538316275939108010012928887684831864021954703974119585129331788519441179410698 (-913693541795889303/250000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2456314423694252057873469211340959610126548254087584369858063362586431846078893559496126819369254616294700573342809125404277159842537757778590833147633080092432884060523491155421563490631138995461112395190928582650341672600672832446363753096110345 (-45692377438950620979/12500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2160583295148382366922922125414617413047482552287795717127380048499768847593167375402340740942643748764113337856622169711175949383109897743745805006273188098655690450973704542890723254716250988751535014447723199135907035674011460802044893972820098 (-228486244972215987/62500000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2275764596895164050913720529689883016711736834327372102888606600380461137911617648803298493622435065695218485935710090672449976137383185840197097232524201321646385439320168050622134587715511951011171590554144520555626965408289996049806522485113089 (-452522127533432709/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1550830466091802358346732014363295121455387260044541116672303212299941982447869954441613150555484420974632949575456262371664259547279859980448436066852496963678337254204934149285323463395292468416762900300139601580149915349432264426662775453450500 (-182307024720023061003/50000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1731217916320677143172097897049178570856776455680892147025585601165860178216801609249021633469073364751433355821100208526118095304230996165453890811460381540084694556594120366954795614547933595350526388225953644061607583463403135703285178919616778 (-223374693905059166097/62500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1625247356494869236203158471127456817085828682420403963129030363437882586729692462560041697848846835172275041493810084970645938924398145224013015795204472110254091907414996966379282003497167724360560197998968287986160148291920727183484238420312330 (-891829331500086351/250000000000000000:ℚ) true))))

private theorem p98_cap_checked : ∀ j,ClippedCapPowers.Valid (p98_model.capPower j) (p98_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p98_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤101) (j : Fin n) :
    Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p98_supportThrough32 : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p98_supportThrough64 : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p98_supportThrough96 : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p98_model.core.support (p98_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p98_supportThrough101 : ∀ j : Fin 5,((p98_model.core.support (p98_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 5,((p98_model.core.support (p98_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p98_support_checked : ∀ j,((p98_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p98_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p98_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p98_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p98_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p98_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p98_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h101 : j.val<101
  · let offset : Fin 5 := ⟨j.val-96,by omega⟩
    have atIndex : p98_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p98_supportThrough101 offset
    rwa [atIndex] at valid
  omega

private def p98_packedTree0 : ScopedClippedTree 101 16 :=
  .split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3145374636848719821301513616185395756702317139111670586850191262887590757327580360187765739367245278924284677763058478004501300111744620944194083950906182009022990782934247628404932923016392265681729073918181900359973915410340169477812175606710528 (-452842414131026667/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3112124087987468668068638217793420971346776127034647424759255520576042964509765311564025628248458595003951912568084462951376806047009031101680121344819475070755568858672741641255488302688393616140095664335402648665323614357560042469798893358481667 (-182746140906388599/50000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1642584141926494346267283152089959442172933309577736177768827695827224875613405077022213432890330368493549594159542206093028421182193597611593671992657684083101416005577789575179787701376905248304160033778738314951075641557596417185763782172410117 (-457107435830282718927/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4853662920249/5000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 1444365483414569680137527155138305278149847842772694136704276578834308349574565943516719434535269072375891095316035360870963049164629891418414993884992473119123084661594912332490997483537227943104375220937121696309726979262894418801850266367361285 (-1823563650341045717241/500000000000000000000:ℚ) true))))

private theorem p98_packedTree0OK : p98_packedTree0.check p98_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def p98_packedTree1 : ScopedClippedTree 101 16 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2429695423561950554405682492449149072540139916718862471304713876573573670351905898595953905897812890180475359662980269174621490673345546302086316211325120372257743470545899135248028582218702710487380193406837484792433947807576730039073572839972994 (-455695264417986363/125000000000000000:ℚ) true)

private theorem p98_packedTree1OK : p98_packedTree1.check p98_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def p98_packedTree2 : ScopedClippedTree 101 16 :=
  .split 2 true p98_packedTree0 p98_packedTree1

private theorem p98_packedTree2OK : p98_packedTree2.check p98_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p98_packedTree0OK,p98_packedTree1OK⟩

private def p98_packedTree3 : ScopedClippedTree 101 16 :=
  .split 2 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3069723095851383773585226994487359232726974905464369007712168178344236355900036069919914131322030290349414626881677674886037781038998037050254753676949855560370362309104062619851310848299628299872201165838802651893916161492182497237130810833305857 (-905499867682779453/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2711669656924847278967080483913819370000792818423316691592364329405485032111969566378682793536951900799207372961614458923518833175164395935790401606068602652762020334137622603034602157448725208607393266709455452424690533292392086043478138554159233 (-181726093963405707/50000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1534457599449699202453108524385327366918035164432593919536220670939789695403369052282047340121120708430184281899002434594250115554183124603398706761700257008079845102930862128130569173071186983326631683745814429384991828767566312586549227514560772 (-182129182238749793961/50000000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1712817009554517531717117759758509707228598591791681185988931924310404752292909790692659156224296891769360803463554348771621897895321689805554479391166595774687269623395571734777217502451658796585810527679325891553684674236953978833083890380898570 (-445155424817074407/125000000000000000:ℚ) true))

private theorem p98_packedTree3OK : p98_packedTree3.check p98_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def p98_packedTree4 : ScopedClippedTree 101 16 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2492145910891930038668878135151865186118179986359441873146986059119910324272345726369885149618380143102589572572937035983592133813051512026394037134073267021866087811270538316275939108010012928887684831864021954703974119585129331788519441179410698 (-913693541795889303/250000000000000000:ℚ) true)

private theorem p98_packedTree4OK : p98_packedTree4.check p98_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def p98_packedTree5 : ScopedClippedTree 101 16 :=
  .split 1 true p98_packedTree3 p98_packedTree4

private theorem p98_packedTree5OK : p98_packedTree5.check p98_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p98_packedTree3OK,p98_packedTree4OK⟩

private def p98_packedTree6 : ScopedClippedTree 101 16 :=
  .split 0 true p98_packedTree2 p98_packedTree5

private theorem p98_packedTree6OK : p98_packedTree6.check p98_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p98_packedTree2OK,p98_packedTree5OK⟩

private def p98_packedTree7 : ScopedClippedTree 101 16 :=
  .split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2456314423694252057873469211340959610126548254087584369858063362586431846078893559496126819369254616294700573342809125404277159842537757778590833147633080092432884060523491155421563490631138995461112395190928582650341672600672832446363753096110345 (-45692377438950620979/12500000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2160583295148382366922922125414617413047482552287795717127380048499768847593167375402340740942643748764113337856622169711175949383109897743745805006273188098655690450973704542890723254716250988751535014447723199135907035674011460802044893972820098 (-228486244972215987/62500000000000000:ℚ) true))

private theorem p98_packedTree7OK : p98_packedTree7.check p98_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def p98_packedTree8 : ScopedClippedTree 101 16 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2275764596895164050913720529689883016711736834327372102888606600380461137911617648803298493622435065695218485935710090672449976137383185840197097232524201321646385439320168050622134587715511951011171590554144520555626965408289996049806522485113089 (-452522127533432709/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1550830466091802358346732014363295121455387260044541116672303212299941982447869954441613150555484420974632949575456262371664259547279859980448436066852496963678337254204934149285323463395292468416762900300139601580149915349432264426662775453450500 (-182307024720023061003/50000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1731217916320677143172097897049178570856776455680892147025585601165860178216801609249021633469073364751433355821100208526118095304230996165453890811460381540084694556594120366954795614547933595350526388225953644061607583463403135703285178919616778 (-223374693905059166097/62500000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1625247356494869236203158471127456817085828682420403963129030363437882586729692462560041697848846835172275041493810084970645938924398145224013015795204472110254091907414996966379282003497167724360560197998968287986160148291920727183484238420312330 (-891829331500086351/250000000000000000:ℚ) true))

private theorem p98_packedTree8OK : p98_packedTree8.check p98_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def p98_packedTree9 : ScopedClippedTree 101 16 :=
  .split 0 true p98_packedTree7 p98_packedTree8

private theorem p98_packedTree9OK : p98_packedTree9.check p98_model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p98_packedTree7OK,p98_packedTree8OK⟩

private def p98_packedTree10 : ScopedClippedTree 101 16 :=
  .split 2 false p98_packedTree6 p98_packedTree9

private theorem p98_packedTree10OK : p98_packedTree10.check p98_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p98_packedTree6OK,p98_packedTree9OK⟩

private theorem p98_tree_checked : p98_tree.check p98_model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  rw [show p98_tree=p98_packedTree10 from rfl]
  exact p98_packedTree10OK

private theorem p98_numeric300PositiveNoncyclic61d20To153d50SharedTbfhGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p98_model.core.parameters p X p98_model.core.orders p98_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p98_model.core.signs i (p98_model.core.orders i 0))
    (bank : p98_tree.BanksSound p98_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).Contains X p98_model.core.orders p98_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p98_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p98_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p98_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p98_cap_checked,fun j => Fin.elim0 j⟩ ranges p98_tree bank p98_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTbfhGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p98_model.core.parameters.k:ℝ) (p98_model.core.parameters.A:ℝ)
      (p98_model.core.parameters.d:ℝ) (pairOrbitRow P) p98_model.core.orders p98_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).Contains (pairOrbitRow P) p98_model.core.orders p98_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p98_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p98_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p98_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p98_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p98_model.core.parameters.firstTail:ℝ)+(p98_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p98_model.core.signs i (p98_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p98_numeric300PositiveNoncyclic61d20To153d50SharedTbfhGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · exact fun _ j => Fin.elim0 j
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · exact fun _ j => Fin.elim0 j
            · intro region
              simp only [RatioRanges.Contains] at region
              have pair0 (r : Fin 3) : (![(⟨(3009240526003/5000000000000:ℚ), (7926361501439/10000000000000:ℚ)⟩ : RatInterval),(⟨(2632532940489/10000000000000:ℚ), (6672436914561/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (2414840822313/10000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
                fin_cases r
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
                  have ranges := region 0
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 0).loM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 0).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 0).loS=(0:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 0).hiS=(1/2:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect4 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
                  rw [show e 0=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
                    simpa only [show p98_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 0 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
                  have ranges := region 1
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 1).loM=(3/4:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 1).hiM=(1:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 1).loS=(3/4:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 1).hiS=(1:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (3/4 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (3/4 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect9 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
                  rw [show e 1=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
                    simpa only [show p98_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 1 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
                · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                    orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
                  have ranges := region 2
                  rw [show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 2).loM=(0:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 2).hiM=(1/2:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 2).loS=(0:ℚ) by decide +kernel,
                    show (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) 2).hiS=(1/2:ℚ) by decide +kernel] at ranges
                  simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                  have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                  have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                  have magnitude := pairGradient300PositiveNoncyclic61d20To153d50SharedRect1 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
                  rw [show e 1=0 by rw [he]; rfl] at magnitude
                  have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
                    simpa only [show p98_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                      orderedOrbit_pair_orientation ordered 2 0
                  exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
              have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 1 0 hα hβ pair0
              have level0 : (⟨(-2945627783767/10000000000000:ℚ), (73487795917/78125000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 1) 0) :=
                RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
              have endpoint0 : signedCoordinatePower (1/(p-1)) (73487795917/78125000000 : ℝ)≤(4853662920249/5000000000000 : ℝ) := by
                rw [signedCoordinatePower_of_nonneg (by norm_num : 0≤(73487795917/78125000000 : ℝ))]
                exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(73487795917/78125000000 : ℝ)) (by norm_num : (73487795917/78125000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(73487795917/78125000000:ℚ)) (y:=(4853662920249/5000000000000:ℚ)) (p:=(50/103:ℚ)) ⟨73487795917, 39062500000, -1⟩ ⟨4853662920249, 2500000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
              have bound0 := coordinate_upper_of_gradient_upper hp (context.rowNonzero 1) 0
                (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.2) endpoint0
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4853662920249/5000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-4853662920249/5000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow (coordForm 1 0-(fun t => (4853662920249/5000000000000:ℚ)*rowForm 1 t)) := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
              · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(27/1000:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (27/1000:ℚ) 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact (by simp only [rowOk,weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,
                  dot_pairNorm,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr (floor 1))
      · exact fun _ j => Fin.elim0 j
    · constructor
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · constructor
            · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · constructor
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p99_supportWords : Array ℕ := #[831721600508532574339336218769449742739641353084119000230005912811994080739825319674155920726559149896407673293233009134554995612263295490595587865056219588204009630372776573186040892499343452463941961889267121902191928008261653046589967052107494115281122572864542090584503437845303083288241133078727663936951262611614201786650388014576846325220700734947024409013468006145071519577998213243426057845688169399011615,
  1025398157540691621893549131792158397477086897530203361127001377436988009296520957508061146137335990641713625968329656838452842421685262074761233185186955363076616087232039064570383982913136074353535457445025644767079075210536898552039104960431487411818605514068326820189955851114396557707169153323391609522482465799833372577628728839184658179366166994611513488544974172034486763491107883235727892398267357080843384,
  364950394540875326051570620422175882113779369436022373044858659424921908586179061889492934872442506079488403794785701518348753572566964023615073513240146415200615370312533686277310164409969038487377891530215920954649487238298502755223228800592701420554703922640392151427147213727064419924709415049411830738213650412257777748645849765167536509907531417949472088467110410779798304891682058934863600817606967819206972,
  1014482117312317572583306786950295727231482945218149157248279681809568962755797805174219928952668060769173290919577689532158186366297969476262488532938176349669683051657079859088137489222459166882468145205938070383650921225781861807028698372224235257558892411724678066953050387588298570164856582501461956839017194944157183361353362492475329242608999035964238885711464607812914029985979282490901669477640453412843934,
  935548450120578467241265100254623848106501411223451397288361668500057158617302979279225302263465845645561941887386559572033457421731112061709726423672592159311722000957160813230910961162677509648336149412899444729588794498305754493815654046503368986375554238907770527316400464690668657801524645109644462609213671265193118183389765082913098163374496659497149363761506264108542116668801221269382387453256097672420239,
  546562084366180769633630307967927178085660698071783296399896995234040005479213534585475301013381046527180647102483057163682182722622895359959990278620905678620230940067891038286399968563827154264083512630669204075516124274392254495748091325496157442850368862240246991036913673537741613092382921718364521425072628323119291802530696615254691105648101675441976159433013434064278403002072861672616299364492014349730947,
  316219916133530431417555926144306212391972657863825274125956507846721354209521667255215078345678428123311541672094201162684080094680214321262057036351990652128493477388922459751777519550750256757112019539926552991463708151509494832736564056083341931561889952251220945006655844394577460]

private def p99_model : ClippedChartReplay 64 107 19 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p99_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8727174678349/10000000000000:ℚ),(826819128901/2500000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3587895832067/5000000000000:ℚ),(671973400153/1250000000000:ℚ),(304791517247/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3710347570003/5000000000000:ℚ),(641360465669/1250000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2107801821183/2500000000000:ℚ),(2060185790313/5000000000000:ℚ),(243565648279/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2059590203229/2500000000000:ℚ),(2156609026221/5000000000000:ℚ),(14962173111/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7958220621173/10000000000000:ℚ),(2156609026221/5000000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8247490328897/10000000000000:ℚ),(2060185790313/5000000000000:ℚ),(213641302057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3907438929967/5000000000000:ℚ),(31098594359/100000000000:ℚ),(8532194659/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1530808363297/2500000000000:ℚ),(641360465669/1250000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20792507063/50000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(20792507063/50000000000:ℚ),(20792507063/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p99_tree : ScopedClippedTree 107 19 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179233381557658352581864158544593598620624173073403179005181927118995274728423756268123036270352520364316221816651646060001046628134873872596677962777031925275848934671757495580678332538715683978828303640064350365932166753330835971289385244958850 (-915434176205485551/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3150024951789300652355228117286976750051171208260403799667265390313683027770900081926362654032981004048228984343439857575708511927851799552254078853963125262045163348689881618681957760119413470545737801819355907884885618999391557536602841917489411 (-181404769620445977/50000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3171861813461315083207807165186699297548458286455725606994561442632952194714639081550628983522369164869317751936726603299684214554630198696696628733672728893691282422189202985531622851500082970493043307491990707468451261168385651387391801444335874 (-913311607311399219/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3104616633050124015362094705138851706436771304494357435581897906714759811805879771098904764111951194882771166655994758022338942611169726680624389620310713769199724655969684247881820038253292283264970138959060331198729146628334136749895143750435074 (-22348722319830639/6250000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3140580985644763572000919433042566751638727360786385107538739559719359138627635150414802887410339499496004921660272933487963201028486673021623740739186330060736487384903557628783790812243977251745039285326029150377520657556287469975445305691431042 (-904304529116074917/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3168496315504838814218934746566280612279258547634081694861079866226769557183054127251475478161398348132541107351110544911708715746778350469930950104408962715706240623872490144185452560116335313735240714967194681542689154680968065214993629419471113 (-912342505676529603/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3130214306956146059729399627809313191207026631424409144826112888859580893494653851392626728875769171844084320994940161077396484557515631951719034503296814595083662723389733680477852397785278092928641873266568873747656941246488469338486700537086219 (-901319512528996917/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173259804362258746848526519017934775826566860680117873912496192583259228571745429673012314345766152906256907442002789704007400917979386370113812731837223735282612318389272498632367303344197881354234772208534106841910672908404263861525308257141005 (-22842852777124821/6250000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3167165134982880974913441221209862998773472659388769473411207742281631666231064943673145045904141187143499401700134121163300535836009076295466502912601371925494413466562873013670003927262939722319017313665090565877468642071073941595395625230860546 (-91195921116577112169/25000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3159094050497438640607365786014264939339721977077378878267374472314941156845799376615789430215688271547238438525942289712477239279350655153451822301667721542664723399778528182799325582854037502995162872596507008917450177391764017853205674709180546 (-45481760542471083/12500000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3145313426559980614713491019119177942064167331432548231006042624834498972669372777082174073983489140533375357201136445790595658462569089327135973029101807425115826853615847427423606138949433195867645072709884354254556762422636233688579604375732489 (-912635757646970691/250000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3172398067684534532794787498495203344523178336484399640866316435606591904619672901435837741589162163767101001521189849041674176370500896363911697609309217397971133791151914927977175179557483598257844970091758598117525164383775185684451147473551625 (-913465983786077451/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2850066328139916259602078226313014307654814276206285214831044180708726670372149200541230557958121244527011355504628071464194694185312629138996761470080151222617567685884315416680114151075559914450184030922181449716946035960840076906832358600671490 (-909095503006320537/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2491281856037313171192617275335941169795958718498679310599358357780572997557611554834400102451737320540044101613093135612058756408666157962548562149856635351405631314002698789913598550698170455824773204119044812012212783653215803276647751077625986 (-183033837377868003/50000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1791660758273869983165887719940645273922885179774084808955300177831640815012086463993213978693030898339603370344538734960696463921170035455092357308743391214632983452300394072179032491049603058344400599217561711144960825286887963541012632940961922 (-111023218043422929/31250000000000000:ℚ) true)))))

private theorem p99_cap_checked : ∀ j,ClippedCapPowers.Valid (p99_model.capPower j) (p99_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p99_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤107) (j : Fin n) :
    Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p99_supportThrough32 : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p99_supportThrough64 : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p99_supportThrough96 : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p99_model.core.support (p99_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p99_supportThrough107 : ∀ j : Fin 11,((p99_model.core.support (p99_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 11,((p99_model.core.support (p99_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p99_support_checked : ∀ j,((p99_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p99_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p99_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p99_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p99_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p99_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p99_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h107 : j.val<107
  · let offset : Fin 11 := ⟨j.val-96,by omega⟩
    have atIndex : p99_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p99_supportThrough107 offset
    rwa [atIndex] at valid
  omega

private def p99_packedTree0 : ScopedClippedTree 107 19 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179233381557658352581864158544593598620624173073403179005181927118995274728423756268123036270352520364316221816651646060001046628134873872596677962777031925275848934671757495580678332538715683978828303640064350365932166753330835971289385244958850 (-915434176205485551/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3150024951789300652355228117286976750051171208260403799667265390313683027770900081926362654032981004048228984343439857575708511927851799552254078853963125262045163348689881618681957760119413470545737801819355907884885618999391557536602841917489411 (-181404769620445977/50000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3171861813461315083207807165186699297548458286455725606994561442632952194714639081550628983522369164869317751936726603299684214554630198696696628733672728893691282422189202985531622851500082970493043307491990707468451261168385651387391801444335874 (-913311607311399219/250000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3104616633050124015362094705138851706436771304494357435581897906714759811805879771098904764111951194882771166655994758022338942611169726680624389620310713769199724655969684247881820038253292283264970138959060331198729146628334136749895143750435074 (-22348722319830639/6250000000000000:ℚ) true))

private theorem p99_packedTree0OK : p99_packedTree0.check p99_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def p99_packedTree1 : ScopedClippedTree 107 19 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3140580985644763572000919433042566751638727360786385107538739559719359138627635150414802887410339499496004921660272933487963201028486673021623740739186330060736487384903557628783790812243977251745039285326029150377520657556287469975445305691431042 (-904304529116074917/250000000000000000:ℚ) true)

private theorem p99_packedTree1OK : p99_packedTree1.check p99_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def p99_packedTree2 : ScopedClippedTree 107 19 :=
  .split 0 true p99_packedTree0 p99_packedTree1

private theorem p99_packedTree2OK : p99_packedTree2.check p99_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p99_packedTree0OK,p99_packedTree1OK⟩

private def p99_packedTree3 : ScopedClippedTree 107 19 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3168496315504838814218934746566280612279258547634081694861079866226769557183054127251475478161398348132541107351110544911708715746778350469930950104408962715706240623872490144185452560116335313735240714967194681542689154680968065214993629419471113 (-912342505676529603/250000000000000000:ℚ) true)

private theorem p99_packedTree3OK : p99_packedTree3.check p99_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p99_packedTree4 : ScopedClippedTree 107 19 :=
  .split 1 true p99_packedTree2 p99_packedTree3

private theorem p99_packedTree4OK : p99_packedTree4.check p99_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p99_packedTree2OK,p99_packedTree3OK⟩

private def p99_packedTree5 : ScopedClippedTree 107 19 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3130214306956146059729399627809313191207026631424409144826112888859580893494653851392626728875769171844084320994940161077396484557515631951719034503296814595083662723389733680477852397785278092928641873266568873747656941246488469338486700537086219 (-901319512528996917/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173259804362258746848526519017934775826566860680117873912496192583259228571745429673012314345766152906256907442002789704007400917979386370113812731837223735282612318389272498632367303344197881354234772208534106841910672908404263861525308257141005 (-22842852777124821/6250000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3167165134982880974913441221209862998773472659388769473411207742281631666231064943673145045904141187143499401700134121163300535836009076295466502912601371925494413466562873013670003927262939722319017313665090565877468642071073941595395625230860546 (-91195921116577112169/25000000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3159094050497438640607365786014264939339721977077378878267374472314941156845799376615789430215688271547238438525942289712477239279350655153451822301667721542664723399778528182799325582854037502995162872596507008917450177391764017853205674709180546 (-45481760542471083/12500000000000000:ℚ) true))

private theorem p99_packedTree5OK : p99_packedTree5.check p99_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def p99_packedTree6 : ScopedClippedTree 107 19 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3145313426559980614713491019119177942064167331432548231006042624834498972669372777082174073983489140533375357201136445790595658462569089327135973029101807425115826853615847427423606138949433195867645072709884354254556762422636233688579604375732489 (-912635757646970691/250000000000000000:ℚ) true)

private theorem p99_packedTree6OK : p99_packedTree6.check p99_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p99_packedTree7 : ScopedClippedTree 107 19 :=
  .split 2 true p99_packedTree5 p99_packedTree6

private theorem p99_packedTree7OK : p99_packedTree7.check p99_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p99_packedTree5OK,p99_packedTree6OK⟩

private def p99_packedTree8 : ScopedClippedTree 107 19 :=
  .split 2 true
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3172398067684534532794787498495203344523178336484399640866316435606591904619672901435837741589162163767101001521189849041674176370500896363911697609309217397971133791151914927977175179557483598257844970091758598117525164383775185684451147473551625 (-913465983786077451/250000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2850066328139916259602078226313014307654814276206285214831044180708726670372149200541230557958121244527011355504628071464194694185312629138996761470080151222617567685884315416680114151075559914450184030922181449716946035960840076906832358600671490 (-909095503006320537/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 2491281856037313171192617275335941169795958718498679310599358357780572997557611554834400102451737320540044101613093135612058756408666157962548562149856635351405631314002698789913598550698170455824773204119044812012212783653215803276647751077625986 (-183033837377868003/50000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 1791660758273869983165887719940645273922885179774084808955300177831640815012086463993213978693030898339603370344538734960696463921170035455092357308743391214632983452300394072179032491049603058344400599217561711144960825286887963541012632940961922 (-111023218043422929/31250000000000000:ℚ) true)))

private theorem p99_packedTree8OK : p99_packedTree8.check p99_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def p99_packedTree9 : ScopedClippedTree 107 19 :=
  .split 1 true p99_packedTree7 p99_packedTree8

private theorem p99_packedTree9OK : p99_packedTree9.check p99_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p99_packedTree7OK,p99_packedTree8OK⟩

private def p99_packedTree10 : ScopedClippedTree 107 19 :=
  .split 2 false p99_packedTree4 p99_packedTree9

private theorem p99_packedTree10OK : p99_packedTree10.check p99_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p99_packedTree4OK,p99_packedTree9OK⟩

private theorem p99_tree_checked : p99_tree.check p99_model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  rw [show p99_tree=p99_packedTree10 from rfl]
  exact p99_packedTree10OK

private theorem p99_numeric300PositiveNoncyclic61d20To153d50SharedTafGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p99_model.core.parameters p X p99_model.core.orders p99_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p99_model.core.signs i (p99_model.core.orders i 0))
    (bank : p99_tree.BanksSound p99_model p X (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true))
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains X p99_model.core.orders p99_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p99_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p99_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p99_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p99_cap_checked,fun j => Fin.elim0 j⟩ ranges p99_tree bank p99_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTafGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p99_model.core.parameters.k:ℝ) (p99_model.core.parameters.A:ℝ)
      (p99_model.core.parameters.d:ℝ) (pairOrbitRow P) p99_model.core.orders p99_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).Contains (pairOrbitRow P) p99_model.core.orders p99_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p99_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p99_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p99_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p99_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p99_model.core.parameters.firstTail:ℝ)+(p99_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p99_model.core.signs i (p99_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p99_numeric300PositiveNoncyclic61d20To153d50SharedTafGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · exact fun _ j => Fin.elim0 j
            · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
      · constructor
        · constructor
          · exact fun _ j => Fin.elim0 j
          · exact fun _ j => Fin.elim0 j
        · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p100_supportWords : Array ℕ := #[2324190837731181944525024065280707941116971376339722512987710527218755467703707196477836650497904590877517382416989620297929540635451427960123947897284396344872750753263696604181442972091883013293363953817327407399313527400241816456859609052427224046901898969]

private def p100_model : ClippedChartReplay 64 10 2 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p100_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(2060185790313/5000000000000:ℚ),(1541027335097/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p100_tree : ScopedClippedTree 10 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3152545044494027059591657520474097257001136756145580623733398928493026988493771175050761537419567754925426261390047323046788529488266012289018036941056786532925476499983816213221305398271714133653184562856641098329815403813488387006852011269882112 (-453874743963748731/125000000000000000:ℚ) true)

private theorem p100_cap_checked : ∀ j,ClippedCapPowers.Valid (p100_model.capPower j) (p100_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p100_support_checked : ∀ j,((p100_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 10,((p100_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p100_packedTree0 : ScopedClippedTree 10 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3152545044494027059591657520474097257001136756145580623733398928493026988493771175050761537419567754925426261390047323046788529488266012289018036941056786532925476499983816213221305398271714133653184562856641098329815403813488387006852011269882112 (-453874743963748731/125000000000000000:ℚ) true)

private theorem p100_packedTree0OK : p100_packedTree0.check p100_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private theorem p100_tree_checked : p100_tree.check p100_model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  rw [show p100_tree=p100_packedTree0 from rfl]
  exact p100_packedTree0OK

private theorem p100_numeric300PositiveNoncyclic61d20To153d50SharedTaelGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p100_model.core.parameters p X p100_model.core.orders p100_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p100_model.core.signs i (p100_model.core.orders i 0))
    (bank : p100_tree.BanksSound p100_model p X ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true))
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true).Contains X p100_model.core.orders p100_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p100_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p100_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p100_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p100_cap_checked,fun j => Fin.elim0 j⟩ ranges p100_tree bank p100_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaelGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p100_model.core.parameters.k:ℝ) (p100_model.core.parameters.A:ℝ)
      (p100_model.core.parameters.d:ℝ) (pairOrbitRow P) p100_model.core.orders p100_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true).Contains (pairOrbitRow P) p100_model.core.orders p100_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p100_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p100_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p100_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p100_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p100_model.core.parameters.firstTail:ℝ)+(p100_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p100_model.core.signs i (p100_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p100_numeric300PositiveNoncyclic61d20To153d50SharedTaelGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p101_supportWords : Array ℕ := #[183302715209854281525112153912915739511620468866074234180485885918220842556403030091392352221295790513293169414196973020744138620571372123018074484322921909801654314122404996947117179868335853784102917834758275383857456791460908257736198802926985710302225241382225361345861049289402656]

private def p101_model : ClippedChartReplay 64 11 2 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p101_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def p101_tree : ScopedClippedTree 11 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179373514048473638295848168725439090362200615586180894285283618850837638208609146561237321846208147750001300830396879601750784277827517814625729752287104972457413415750227485750646053688177622937816555418568718584595147330781796375802868337803520 (-18309490642099923/5000000000000000:ℚ) true)

private theorem p101_cap_checked : ∀ j,ClippedCapPowers.Valid (p101_model.capPower j) (p101_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p101_support_checked : ∀ j,((p101_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 11,((p101_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p101_packedTree0 : ScopedClippedTree 11 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179373514048473638295848168725439090362200615586180894285283618850837638208609146561237321846208147750001300830396879601750784277827517814625729752287104972457413415750227485750646053688177622937816555418568718584595147330781796375802868337803520 (-18309490642099923/5000000000000000:ℚ) true)

private theorem p101_packedTree0OK : p101_packedTree0.check p101_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private theorem p101_tree_checked : p101_tree.check p101_model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  rw [show p101_tree=p101_packedTree0 from rfl]
  exact p101_packedTree0OK

private theorem p101_numeric300PositiveNoncyclic61d20To153d50SharedTaekjGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p101_model.core.parameters p X p101_model.core.orders p101_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p101_model.core.signs i (p101_model.core.orders i 0))
    (bank : p101_tree.BanksSound p101_model p X (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true))
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true).Contains X p101_model.core.orders p101_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p101_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p101_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p101_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p101_cap_checked,fun j => Fin.elim0 j⟩ ranges p101_tree bank p101_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekjGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p101_model.core.parameters.k:ℝ) (p101_model.core.parameters.A:ℝ)
      (p101_model.core.parameters.d:ℝ) (pairOrbitRow P) p101_model.core.orders p101_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true).Contains (pairOrbitRow P) p101_model.core.orders p101_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p101_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p101_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p101_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p101_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p101_model.core.parameters.firstTail:ℝ)+(p101_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p101_model.core.signs i (p101_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p101_numeric300PositiveNoncyclic61d20To153d50SharedTaekjGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p102_supportWords : Array ℕ := #[759064983552830458497798144582114332807478095723943451276488996280386879838513067801143411444416081437902488672585724697621586349603902743095671514554210495399064221015387322595627725217736466602477875677475]

private def p102_model : ClippedChartReplay 64 8 3 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p102_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def p102_tree : ScopedClippedTree 8 3 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3152672596316987336704380895529070093879299862808486127959969114487319955448339649179786738813194220597045896824162716312611726289129197377944493490419058500831659672597135228150182360691522149173855357420213070636599427218104965669006498902872194 (-907786201876132479/250000000000000000:ℚ) true)

private theorem p102_cap_checked : ∀ j,ClippedCapPowers.Valid (p102_model.capPower j) (p102_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p102_support_checked : ∀ j,((p102_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 8,((p102_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p102_packedTree0 : ScopedClippedTree 8 3 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3152672596316987336704380895529070093879299862808486127959969114487319955448339649179786738813194220597045896824162716312611726289129197377944493490419058500831659672597135228150182360691522149173855357420213070636599427218104965669006498902872194 (-907786201876132479/250000000000000000:ℚ) true)

private theorem p102_packedTree0OK : p102_packedTree0.check p102_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private theorem p102_tree_checked : p102_tree.check p102_model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  rw [show p102_tree=p102_packedTree0 from rfl]
  exact p102_packedTree0OK

private theorem p102_numeric300PositiveNoncyclic61d20To153d50SharedTaekidGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p102_model.core.parameters p X p102_model.core.orders p102_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p102_model.core.signs i (p102_model.core.orders i 0))
    (bank : p102_tree.BanksSound p102_model p X ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true))
    (ranges : ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true).Contains X p102_model.core.orders p102_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p102_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p102_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p102_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p102_cap_checked,fun j => Fin.elim0 j⟩ ranges p102_tree bank p102_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekidGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p102_model.core.parameters.k:ℝ) (p102_model.core.parameters.A:ℝ)
      (p102_model.core.parameters.d:ℝ) (pairOrbitRow P) p102_model.core.orders p102_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true).Contains (pairOrbitRow P) p102_model.core.orders p102_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p102_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p102_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p102_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p102_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p102_model.core.parameters.firstTail:ℝ)+(p102_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p102_model.core.signs i (p102_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p102_numeric300PositiveNoncyclic61d20To153d50SharedTaekidGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p103_supportWords : Array ℕ := #[58560286339649074505647564658326609296276399711339230686640587700884164794999593728458516080934393560768996473550480524537465463872193307759690898643307291928796651030693453520702417607522923990601411729340190213174341644055197058125]

private def p103_model : ClippedChartReplay 64 9 2 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p103_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def p103_tree : ScopedClippedTree 9 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3132286965473653432208114108716293778374023077319496686456188478543375636598628050908807227486765937958936651656190183820810461872382035918445240953119227931268302555905175306717385566731436457367813297580396786814492197457676571245735358637867264 (-901916338212289419/250000000000000000:ℚ) true)

private theorem p103_cap_checked : ∀ j,ClippedCapPowers.Valid (p103_model.capPower j) (p103_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p103_support_checked : ∀ j,((p103_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 9,((p103_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p103_packedTree0 : ScopedClippedTree 9 2 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3132286965473653432208114108716293778374023077319496686456188478543375636598628050908807227486765937958936651656190183820810461872382035918445240953119227931268302555905175306717385566731436457367813297580396786814492197457676571245735358637867264 (-901916338212289419/250000000000000000:ℚ) true)

private theorem p103_packedTree0OK : p103_packedTree0.check p103_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private theorem p103_tree_checked : p103_tree.check p103_model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  rw [show p103_tree=p103_packedTree0 from rfl]
  exact p103_packedTree0OK

private theorem p103_numeric300PositiveNoncyclic61d20To153d50SharedTaekichGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p103_model.core.parameters p X p103_model.core.orders p103_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p103_model.core.signs i (p103_model.core.orders i 0))
    (bank : p103_tree.BanksSound p103_model p X (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true))
    (ranges : (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).Contains X p103_model.core.orders p103_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p103_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p103_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p103_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p103_cap_checked,fun j => Fin.elim0 j⟩ ranges p103_tree bank p103_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekichGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p103_model.core.parameters.k:ℝ) (p103_model.core.parameters.A:ℝ)
      (p103_model.core.parameters.d:ℝ) (pairOrbitRow P) p103_model.core.orders p103_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true).Contains (pairOrbitRow P) p103_model.core.orders p103_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p103_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p103_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p103_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p103_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p103_model.core.parameters.firstTail:ℝ)+(p103_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p103_model.core.signs i (p103_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p103_numeric300PositiveNoncyclic61d20To153d50SharedTaekichGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p104_supportWords : Array ℕ := #[921877978071538146657405560282380184886815861171708395407372842393092234303596216721623050062856093211395255513069801149635710316910120536945219185487849963141359180269886593616925343458373515868791079475607634702553459213453991046540335989660504362234995698487829890410259076260428287520764552752281902781512314050417225331361033620118891845738570139523996783294366432872417756331943812603439470969158034136353592,
  132260560786842434361286290142255917743035191303652602017325285347201157711824236884182178251815536284796172974328765455928576065172879741946381770011902561]

private def p104_model : ClippedChartReplay 64 22 7 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p104_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(330218347803/2500000000000:ℚ),(-29442813781/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def p104_tree : ScopedClippedTree 22 7 :=
  .split 0 true
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3175075900605688522123978661074305791490042691366390429393074758819414810720278079852413517695539285381464155072873935297918940648380344443217636319417028874592924536581776025017899161462770076767983195591146190090558045030408711440469374746034432 (-457118536867396353/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3154194622705155053793273013724359627512191517855468845102467155909873709771572730068189467703019797374319240228999318793683001583233789165487609516829533294186034555030225549882319004009091552704041580745539623935832177928672298995768103829905664 (-14191006921422071877/3906250000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3157944338946394950812159229190023161224032901715034626042978077486762223452315665296810355452381114095886226614388552235126196484781183908261794799505515683843503080487992555571153438231412140317035595985906009976520894866936598797864842741678210 (-56831509373834841/15625000000000000:ℚ) true))

private theorem p104_cap_checked : ∀ j,ClippedCapPowers.Valid (p104_model.capPower j) (p104_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p104_support_checked : ∀ j,((p104_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 22,((p104_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p104_packedTree0 : ScopedClippedTree 22 7 :=
  .split 0 true
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3175075900605688522123978661074305791490042691366390429393074758819414810720278079852413517695539285381464155072873935297918940648380344443217636319417028874592924536581776025017899161462770076767983195591146190090558045030408711440469374746034432 (-457118536867396353/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3154194622705155053793273013724359627512191517855468845102467155909873709771572730068189467703019797374319240228999318793683001583233789165487609516829533294186034555030225549882319004009091552704041580745539623935832177928672298995768103829905664 (-14191006921422071877/3906250000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3157944338946394950812159229190023161224032901715034626042978077486762223452315665296810355452381114095886226614388552235126196484781183908261794799505515683843503080487992555571153438231412140317035595985906009976520894866936598797864842741678210 (-56831509373834841/15625000000000000:ℚ) true))

private theorem p104_packedTree0OK : p104_packedTree0.check p104_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true true)=true := by
  decide +kernel

private theorem p104_tree_checked : p104_tree.check p104_model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true true)=true := by
  rw [show p104_tree=p104_packedTree0 from rfl]
  exact p104_packedTree0OK

private theorem p104_numeric300PositiveNoncyclic61d20To153d50SharedTaekicghGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p104_model.core.parameters p X p104_model.core.orders p104_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p104_model.core.signs i (p104_model.core.orders i 0))
    (bank : p104_tree.BanksSound p104_model p X ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true true))
    (ranges : ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true true).Contains X p104_model.core.orders p104_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p104_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p104_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p104_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p104_cap_checked,fun j => Fin.elim0 j⟩ ranges p104_tree bank p104_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekicghGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p104_model.core.parameters.k:ℝ) (p104_model.core.parameters.A:ℝ)
      (p104_model.core.parameters.d:ℝ) (pairOrbitRow P) p104_model.core.orders p104_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true true).Contains (pairOrbitRow P) p104_model.core.orders p104_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p104_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p104_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p104_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p104_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p104_model.core.parameters.firstTail:ℝ)+(p104_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p104_model.core.signs i (p104_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p104_numeric300PositiveNoncyclic61d20To153d50SharedTaekicghGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j
  · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p105_supportWords : Array ℕ := #[882531732775669699842171674035073515355539607718877104104659915569043772491254838662897960538496967457451833962529023321666940579463714687461329883289883954734871517744283668573392140199404598956917578313943555590328929434572459997204226605822268335822589624339008524553720087073460088350484083014729444684434270638376177558735111744007802459836917361427432642492519620579697678522090274739568238237870269669099811,
  28460958838454026141877386637959994881727937223930038292143803305864262927343857780331972341547146935994702290172021264886078502096449921795348672778228707249953420461943814963699144219178634830522536472407164217147537065736323600557]

private def p105_model : ClippedChartReplay 64 25 5 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p105_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(330218347803/2500000000000:ℚ),(-29442813781/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩]]
  bank := ![]

private def p105_tree : ScopedClippedTree 25 5 :=
  .split 2 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179313085167675936161745844867532892269362529515394918923461478880002579343199699863550589599872126882019368083730317112488822908107323822570216249748981476304958636823253110044640577133375420412841519067106954010574040566916117809514070943813762 (-457728578652226107/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3168350895486952602800300738869553925370378478137117871872791583160537097371428048793640552850960478304499337290207367948560684967644773098299777686018841614466846172255010915167875363161462864888364019274148884740355612873393142673070050557665410 (-456150321939968661/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3149885314190180380924000920342758882058897337176498226599356535615501413305947686745582675382088162844009089169340463996966888553491862745197904579585489422673839294275950012486310975688708051931200078555112875865089402664829257832058705121734786 (-56686476799298901/15625000000000000:ℚ) true))

private theorem p105_cap_checked : ∀ j,ClippedCapPowers.Valid (p105_model.capPower j) (p105_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p105_support_checked : ∀ j,((p105_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 25,((p105_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p105_packedTree0 : ScopedClippedTree 25 5 :=
  .split 2 true
  (.split 1 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179313085167675936161745844867532892269362529515394918923461478880002579343199699863550589599872126882019368083730317112488822908107323822570216249748981476304958636823253110044640577133375420412841519067106954010574040566916117809514070943813762 (-457728578652226107/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3168350895486952602800300738869553925370378478137117871872791583160537097371428048793640552850960478304499337290207367948560684967644773098299777686018841614466846172255010915167875363161462864888364019274148884740355612873393142673070050557665410 (-456150321939968661/125000000000000000:ℚ) true)))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3149885314190180380924000920342758882058897337176498226599356535615501413305947686745582675382088162844009089169340463996966888553491862745197904579585489422673839294275950012486310975688708051931200078555112875865089402664829257832058705121734786 (-56686476799298901/15625000000000000:ℚ) true))

private theorem p105_packedTree0OK : p105_packedTree0.check p105_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private theorem p105_tree_checked : p105_tree.check p105_model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true)=true := by
  rw [show p105_tree=p105_packedTree0 from rfl]
  exact p105_packedTree0OK

private theorem p105_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggdGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p105_model.core.parameters p X p105_model.core.orders p105_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p105_model.core.signs i (p105_model.core.orders i 0))
    (bank : p105_tree.BanksSound p105_model p X (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true))
    (ranges : (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true).Contains X p105_model.core.orders p105_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p105_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p105_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p105_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p105_cap_checked,fun j => Fin.elim0 j⟩ ranges p105_tree bank p105_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekicggdGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p105_model.core.parameters.k:ℝ) (p105_model.core.parameters.A:ℝ)
      (p105_model.core.parameters.d:ℝ) (pairOrbitRow P) p105_model.core.orders p105_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true true).Contains (pairOrbitRow P) p105_model.core.orders p105_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p105_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p105_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p105_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p105_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p105_model.core.parameters.firstTail:ℝ)+(p105_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p105_model.core.signs i (p105_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p105_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggdGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j
  · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p106_supportWords : Array ℕ := #[57896077746459227327172980208883893407504322565208028583664342564932860407634643143522768335666512747338109342753620130970170357876083227466846805666433632303437086573500492610630161628072154894577888789113051772556553533646769194630]

private def p106_model : ClippedChartReplay 64 9 3 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p106_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(330218347803/2500000000000:ℚ),(-29442813781/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩]]
  bank := ![]

private def p106_tree : ScopedClippedTree 9 3 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3177584168003569843396780187478105890128911362420324321347957085850271061281117309202579259688582444042783055765086197799019531550909149656403672889674319703350412894251813205998108317338717414965802027923003373671785275143470967128000777744351488 (-57184956619375563/15625000000000000:ℚ) true)

private theorem p106_cap_checked : ∀ j,ClippedCapPowers.Valid (p106_model.capPower j) (p106_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p106_support_checked : ∀ j,((p106_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 9,((p106_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p106_packedTree0 : ScopedClippedTree 9 3 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3177584168003569843396780187478105890128911362420324321347957085850271061281117309202579259688582444042783055765086197799019531550909149656403672889674319703350412894251813205998108317338717414965802027923003373671785275143470967128000777744351488 (-57184956619375563/15625000000000000:ℚ) true)

private theorem p106_packedTree0OK : p106_packedTree0.check p106_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private theorem p106_tree_checked : p106_tree.check p106_model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  rw [show p106_tree=p106_packedTree0 from rfl]
  exact p106_packedTree0OK

private theorem p106_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggclGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p106_model.core.parameters p X p106_model.core.orders p106_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p106_model.core.signs i (p106_model.core.orders i 0))
    (bank : p106_tree.BanksSound p106_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).Contains X p106_model.core.orders p106_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p106_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p106_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p106_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p106_cap_checked,fun j => Fin.elim0 j⟩ ranges p106_tree bank p106_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekicggclGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p106_model.core.parameters.k:ℝ) (p106_model.core.parameters.A:ℝ)
      (p106_model.core.parameters.d:ℝ) (pairOrbitRow P) p106_model.core.orders p106_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true).Contains (pairOrbitRow P) p106_model.core.orders p106_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p106_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p106_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p106_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p106_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p106_model.core.parameters.firstTail:ℝ)+(p106_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p106_model.core.signs i (p106_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p106_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggclGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p107_supportWords : Array ℕ := #[970418478578122952658430221075949801772870813415228753554892294832925541491026586680742455352314316058537227581837105054018547158943174045285994977051406563961525465701957050152506551873534306783412072099397819866091148378623404822638148021201210069533340076565277421967940860447037165129859240066936995742315398941996838359595395538501409607798425804967837077613061647070223660424676090554910783477431290087353439,
  1012711928098363545099599357985517531827975701465508360475061896917313927023223378265366362901444471956612510953435110554744289000988553566154676178868645238231253655368858679331850073300951653652522050019118989081017079368608733951704336531176715673067993301910685567799680419190692916360626403569635698444170359358200280044606244937659944258652230263421687019498507909290841453261100220606557072666280314334543389,
  10103113656896029095924473723009432772972328015405263441305651988490411561551251013923550738855761619586366751001402378318335181116793699235547580115235095493808207920919411150077975]

private def p107_model : ClippedChartReplay 64 39 3 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p107_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1944075248109/2000000000000:ℚ),(330218347803/2500000000000:ℚ),(5510156151/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩]]
  bank := ![]

private def p107_tree : ScopedClippedTree 39 3 :=
  .split 1 false
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178622581016833817974399299897245731085470809912335906569831066666931588029705843566319074087462632608122247229744114612686620001007745569918702335726347480261122278363536250271850602335197570705151634838660078258038854800604351575666188914790528 (-183051660411686019/50000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3162811234121387168473803555467004206714245224573387116483221972623576393933832211348986159173664478471135214603445078179232660559433452599036119094105713387366557358634212514840898167730209246262111066570179696346397103786511581381358388436570240 (-910705543162413549/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173392279055249221334842706336239789596391797653325262004654977242092157870131574471429467443837200031903333738253096345349454987510653269834482846710392258977041922970395528574210497573616124077966090459356097945384096621998398068053280964542720 (-91375225952538003/25000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3158782164541113348511988006172149711260764676429687524819288276981349890389986651798997980277444997104449086393495355689085422722362525896236149383591882808790413927860796750194992343077283441600806429927257926067555745365156676435649097401696514 (-90954543131792283/25000000000000000:ℚ) true)))

private theorem p107_cap_checked : ∀ j,ClippedCapPowers.Valid (p107_model.capPower j) (p107_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def p107_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤39) (j : Fin n) :
    Fin 39 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p107_supportThrough32 : ∀ j : Fin 32,((p107_model.core.support (p107_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 32,((p107_model.core.support (p107_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p107_supportThrough39 : ∀ j : Fin 7,((p107_model.core.support (p107_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 7,((p107_model.core.support (p107_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p107_support_checked : ∀ j,((p107_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p107_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p107_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h39 : j.val<39
  · let offset : Fin 7 := ⟨j.val-32,by omega⟩
    have atIndex : p107_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p107_supportThrough39 offset
    rwa [atIndex] at valid
  omega

private def p107_packedTree0 : ScopedClippedTree 39 3 :=
  .split 1 false
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3178622581016833817974399299897245731085470809912335906569831066666931588029705843566319074087462632608122247229744114612686620001007745569918702335726347480261122278363536250271850602335197570705151634838660078258038854800604351575666188914790528 (-183051660411686019/50000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3162811234121387168473803555467004206714245224573387116483221972623576393933832211348986159173664478471135214603445078179232660559433452599036119094105713387366557358634212514840898167730209246262111066570179696346397103786511581381358388436570240 (-910705543162413549/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3173392279055249221334842706336239789596391797653325262004654977242092157870131574471429467443837200031903333738253096345349454987510653269834482846710392258977041922970395528574210497573616124077966090459356097945384096621998398068053280964542720 (-91375225952538003/25000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3158782164541113348511988006172149711260764676429687524819288276981349890389986651798997980277444997104449086393495355689085422722362525896236149383591882808790413927860796750194992343077283441600806429927257926067555745365156676435649097401696514 (-90954543131792283/25000000000000000:ℚ) true)))

private theorem p107_packedTree0OK : p107_packedTree0.check p107_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private theorem p107_tree_checked : p107_tree.check p107_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  rw [show p107_tree=p107_packedTree0 from rfl]
  exact p107_packedTree0OK

private theorem p107_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggckbGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p107_model.core.parameters p X p107_model.core.orders p107_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p107_model.core.signs i (p107_model.core.orders i 0))
    (bank : p107_tree.BanksSound p107_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).Contains X p107_model.core.orders p107_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p107_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p107_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p107_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p107_cap_checked,fun j => Fin.elim0 j⟩ ranges p107_tree bank p107_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekicggckbGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p107_model.core.parameters.k:ℝ) (p107_model.core.parameters.A:ℝ)
      (p107_model.core.parameters.d:ℝ) (pairOrbitRow P) p107_model.core.orders p107_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true).Contains (pairOrbitRow P) p107_model.core.orders p107_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p107_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p107_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p107_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p107_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p107_model.core.parameters.firstTail:ℝ)+(p107_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p107_model.core.signs i (p107_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p107_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggckbGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j
  · constructor
    · exact fun _ j => Fin.elim0 j
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def p108_supportWords : Array ℕ := #[962415438368116910391475035668300149645092421960511200325722429311074333891835940293954432690986321745395813996966150509363031309478442740186886861297691578661806408671187618702855419823475456974800789176273007797034075526705874355004721668822819296742772876549334220307213772964917945912389548583345416534495524400836654857348961354282256247710249816365568785447708238232847510943963231694181159450929036081623793,
  58092424837512632480286225474575195844822571281134339217213240127154250612469128187879575177694944091467039155321902864430121570759124267179702681502492084]

private def p108_model : ClippedChartReplay 64 22 2 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP153D50N64 (by decide) (153/103:ℚ) p108_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩]]
  bank := ![]

private def p108_tree : ScopedClippedTree 22 2 :=
  .split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179186861738215831397103278173818787396022717903006117388694847944553544927952342105487379904289306734399040605773325111441216043789561733601140183590274676811086173743834993223070791060714320262950537088638381012774000294248681340979882599448832 (-915420787595774313/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3165309317169098443679595378340744279197189764020473878018298464865104961307479504878198858454220583764791910291004887983673734448476396635630198777326387048185483848127291410203975220886493650671033373788820624456836184607226744261128086169911552 (-911424852974189313/250000000000000000:ℚ) true))

private theorem p108_cap_checked : ∀ j,ClippedCapPowers.Valid (p108_model.capPower j) (p108_model.caps j) (61/20:ℚ) := by
  decide +kernel

private theorem p108_support_checked : ∀ j,((p108_model.core.support j).witness).Valid supportGrid310SharedP153D50N64 (153/103:ℚ) := by
  have packed : ∀ j : Fin 22,((p108_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p108_packedTree0 : ScopedClippedTree 22 2 :=
  .split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3179186861738215831397103278173818787396022717903006117388694847944553544927952342105487379904289306734399040605773325111441216043789561733601140183590274676811086173743834993223070791060714320262950537088638381012774000294248681340979882599448832 (-915420787595774313/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3165309317169098443679595378340744279197189764020473878018298464865104961307479504878198858454220583764791910291004887983673734448476396635630198777326387048185483848127291410203975220886493650671033373788820624456836184607226744261128086169911552 (-911424852974189313/250000000000000000:ℚ) true))

private theorem p108_packedTree0OK : p108_packedTree0.check p108_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private theorem p108_tree_checked : p108_tree.check p108_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  rw [show p108_tree=p108_packedTree0 from rfl]
  exact p108_packedTree0OK

private theorem p108_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggckafGrouped4Support16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p108_model.core.parameters p X p108_model.core.orders p108_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p108_model.core.signs i (p108_model.core.orders i 0))
    (bank : p108_tree.BanksSound p108_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).Contains X p108_model.core.orders p108_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p108_model.core p (61/20:ℚ) (153/50:ℚ) (153/103:ℚ) supportGrid310SharedP153D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP153D50N64,p108_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p108_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p108_cap_checked,fun j => Fin.elim0 j⟩ ranges p108_tree bank p108_tree_checked

theorem exclude300PositiveNoncyclic61d20To153d50SharedTaekicggckafGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (p108_model.core.parameters.k:ℝ) (p108_model.core.parameters.A:ℝ)
      (p108_model.core.parameters.d:ℝ) (pairOrbitRow P) p108_model.core.orders p108_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).Contains (pairOrbitRow P) p108_model.core.orders p108_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p108_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p108_model.core.parameters.k := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p108_model.core.parameters.d := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p108_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p108_model.core.parameters.firstTail:ℝ)+(p108_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/103 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(20/41 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p108_model.core.signs i (p108_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p108_numeric300PositiveNoncyclic61d20To153d50SharedTaekicggckafGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · exact fun _ j => Fin.elim0 j
  · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem relative310Box_rescale {m ell u v w : ℝ} {Y : Matrix3} (hm : 0<m)
    (bounds : RelativeCyclicBox m (m*ell) (m*u) (m*v) (m*w) Y) :
    RelativeCyclicBox 1 ell u v w Y := by
  intro i j
  have h := bounds i j
  by_cases hij : i=j
  · simp only [if_pos hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩
  · simp only [if_neg hij,one_mul] at h ⊢
    exact ⟨le_of_mul_le_mul_left (by nlinarith only [h.1]) hm,
      le_of_mul_le_mul_left (by nlinarith only [h.2]) hm⟩

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold
private abbrev orders : Fin 3 → Fin 3 → Fin 3 := ![![0,1,2],![1,0,2],![2,0,1]]
private abbrev signs : Fin 3 → Fin 3 → Bool := ![![true,true,true],![true,true,true],![true,true,true]]

private theorem sharedConfinement {p K κ : ℝ} (P : PairSignMatrix) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordered : OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ)
      (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(40846220000000000000000/46856173994532848975379:ℚ), (55517/61034:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/61387:ℚ), (25000/30517:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]] := by
  rcases (tailRatioRanges (1:ℚ)).covers_bisection region 0 false with region | region
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false false).covers_bisection region 1 false with region | region
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).covers_bisection region 2 true with region | region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).covers_bisection region 2 false with region | region
        · rcases (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).covers_bisection region 0 true with region | region
          · rcases ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).covers_bisection region 1 true with region | region
            · rcases (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).covers_bisection region 1 true with region | region
              · rcases ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).covers_bisection region 0 true with region | region
                · rcases (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).covers_bisection region 2 true with region | region
                  · rcases ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).covers_bisection region 0 false with region | region
                    · rcases (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).covers_bisection region 1 false with region | region
                      · exact region
                      · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekicggckafGrouped4Support16 P hL hU ordered floor context hα hβ region)
                    · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekicggckbGrouped4Support16 P hL hU ordered floor context hα hβ region)
                  · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekicggclGrouped4Support16 P hL hU ordered floor context hα hβ region)
                · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekicggdGrouped4Support16 P hL hU ordered floor context hα hβ region)
              · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekicghGrouped4Support16 P hL hU ordered floor context hα hβ region)
            · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekichGrouped4Support16 P hL hU ordered floor context hα hβ region)
          · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekidGrouped4Support16 P hL hU ordered floor context hα hβ region)
        · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaekjGrouped4Support16 P hL hU ordered floor context hα hβ region)
      · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTaelGrouped4Support16 P hL hU ordered floor context hα hβ region)
    · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTafGrouped4Support16 P hL hU ordered floor context hα hβ region)
  · rcases ((tailRatioRanges (1:ℚ)).bisect 0 false true).covers_bisection region 1 false with region | region
    · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTbeGrouped4Support16 P hL hU ordered floor context hα hβ region)
    · rcases (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).covers_bisection region 1 true with region | region
      · rcases ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).covers_bisection region 2 false with region | region
        · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTbfgiGrouped4Support16 P hL hU ordered floor context hα hβ region)
        · rcases (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).covers_bisection region 0 true with region | region
          · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTbfgjcGrouped4Support16 P hL hU ordered floor context hα hβ region)
          · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTbfgjdGrouped4Support16 P hL hU ordered floor context hα hβ region)
      · exact False.elim (exclude300PositiveNoncyclic61d20To153d50SharedTbfhGrouped4Support16 P hL hU ordered floor context hα hβ region)

theorem solution {p κ : ℝ} {P : PairSignMatrix}
    (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ) → ℝ) 1)
    (hκ : κ≤cyclicConstant p) (failure : GlobalPairFailure p (cyclicConstant p) κ P)
    (positive : PositiveOrdered p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (positive310Order false)) : RelativeCyclicBox 1 (6827/10000 : ℝ) (104073/100000 : ℝ) (41/50 : ℝ) (59/50 : ℝ) (pairOrbitRow P) := by
  have ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) orders signs := by
    have hs : (fun (_ _ : Fin 3) ↦ true) = signs := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    have ho : positive310Order false=orders := by decide +kernel
    rw [←hs,←ho]
    exact positive.1
  obtain ⟨fixed,floor,context,α,β⟩ := Hlawka290.bridge_positive_noncyclic_inputs_05 hL hU ordinary hκ failure ordered
  have start := signed310TailRanges (ρ:=1) fixed (fun i =>
    by simpa only [Rat.cast_one,one_mul] using (fixed.ordered i).2.2)
  have rational : OrderedChart p ((55517/50000:ℚ):ℝ) ((2464893/1000000:ℚ):ℝ) ((10899/15625:ℚ):ℝ) (pairOrbitRow P) orders signs := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using fixed
  have confined := sharedConfinement P hL hU rational floor context α β start
  obtain ⟨boff01_min, boff02_max, bdiag1_max, boff12_min, boff20_min, boff20_max, boff21_min, boff21_max, bdiag2_min⟩ :=
    Hlawka290.bridge_positive_noncyclic_box_05_bounds_0 P hL hU rational floor context α β confined
  obtain ⟨bdiag0_min, bdiag0_max, boff01_max, boff02_min, boff10_min, boff10_max, bdiag1_min, boff12_max, bdiag2_max⟩ :=
    Hlawka290.bridge_positive_noncyclic_box_05_bounds_1 P hL hU rational floor context α β start confined
  have raw : RelativeCyclicBox (41/50 : ℝ) (279907/500000 : ℝ) (4266993/5000000 : ℝ) (1681/2500 : ℝ) (2419/2500 : ℝ) (pairOrbitRow P) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 0≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag0_min], by linarith only [bdiag0_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 1≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff01_min], by linarith only [boff01_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 0 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 0 2≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff02_min], by linarith only [boff02_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 0≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff10_min], by linarith only [boff10_max]⟩
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 1≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag1_min], by linarith only [bdiag1_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 1 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 1 2≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff12_min], by linarith only [boff12_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 0 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 0≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff20_min], by linarith only [boff20_max]⟩
    · rw [if_neg (by decide +kernel)]
      change (1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 1 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 1≤(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [boff21_min], by linarith only [boff21_max]⟩
    · rw [if_pos (by decide +kernel)]
      change -(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤(41/50 : ℝ)*(pairOrbitRow P) 2 2 ∧ (41/50 : ℝ)*(pairOrbitRow P) 2 2≤-(279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)
      exact ⟨by linarith only [bdiag2_min], by linarith only [bdiag2_max]⟩
  have r0 : (41/50 : ℝ)*(6827/10000 : ℝ)=(279907/500000 : ℝ) := by norm_num
  have r1 : (41/50 : ℝ)*(104073/100000 : ℝ)=(4266993/5000000 : ℝ) := by norm_num
  have r2 : (41/50 : ℝ)*(41/50 : ℝ)=(1681/2500 : ℝ) := by norm_num
  have r3 : (41/50 : ℝ)*(59/50 : ℝ)=(2419/2500 : ℝ) := by norm_num
  apply relative310Box_rescale (m:=(41/50 : ℝ)) (by norm_num)
  simpa only [r0,r1,r2,r3] using raw

#print axioms solution
