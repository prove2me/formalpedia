-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_07_bounds_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T15:52:52.871522+00:00
-- url     : https://prove2.me/submissions/ee07ad25-5280-433a-a406-6bbcd1aa72a2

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

set_option Elab.async false

section
open HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem coordinate_lower_of_gradient_lower {p lower g : ℝ} (hp : 1<p) {v : Fin 3→ℝ}
    (nonzero : v≠0) (j : Fin 3) (gradient : g≤pairMinimumGradient p v j)
    (bound : lower≤signedCoordinatePower (1/(p-1)) g) : lower*lpNorm p v≤v j := by
  have hNorm := lpNorm_pos (zero_lt_one.trans hp) nonzero
  have mono := signedCoordinatePower_monotone
    (show 0≤1/(p-1) from one_div_nonneg.mpr (sub_nonneg.mpr hp.le))
  have ratio := bound.trans (mono gradient)
  rw [signedCoordinatePower_inverts_gradient hp nonzero j] at ratio
  exact (le_div_iff₀ hNorm).mp ratio

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP77D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232236884674, 10232236884677), (10466197917881, 10466197917884), (10701869484937, 10701869484940),
  (10939238281024, 10939238281027), (11178291299661, 11178291299664), (11419015821777, 11419015821780), (11661399405325, 11661399405328),
  (11905429875426, 11905429875429), (12151095314977, 12151095314980), (12398384055734, 12398384055737), (12647284669808, 12647284669811),
  (12897785961562, 12897785961565), (13149876959892, 13149876959895), (13403546910850, 13403546910853), (13658785270616, 13658785270619),
  (13915581698771, 13915581698774), (14173926051870, 14173926051873), (14433808377302, 14433808377305), (14695218907406, 14695218907409),
  (14958148053841, 14958148053844), (15222586402193, 15222586402196), (15488524706804, 15488524706807), (15755953885814, 15755953885817),
  (16024865016404, 16024865016407), (16295249330233, 16295249330236), (16567098209049, 16567098209052), (16840403180480, 16840403180483),
  (17115155913981, 17115155913984), (17391348216942, 17391348216945), (17668972030942, 17668972030945), (17948019428140, 17948019428143),
  (18228482607807, 18228482607810), (18510353892980, 18510353892983), (18793625727238, 18793625727241), (19078290671598, 19078290671601),
  (19364341401519, 19364341401522), (19651770704007, 19651770704010), (19940571474834, 19940571474837), (20230736715837, 20230736715840),
  (20522259532323, 20522259532326), (20815133130556, 20815133130559), (21109350815325, 21109350815328), (21404905987602, 21404905987605),
  (21701792142269, 21701792142272), (22000002865925, 22000002865928), (22299531834757, 22299531834760), (22600372812490, 22600372812493),
  (22902519648389, 22902519648392), (23205966275336, 23205966275339), (23510706707959, 23510706707962), (23816735040823, 23816735040826),
  (24124045446675, 24124045446678), (24432632174739, 24432632174742), (24742489549073, 24742489549076), (25053611966959, 25053611966962),
  (25365993897360, 25365993897363), (25679629879400, 25679629879403), (25994514520913, 25994514520916), (26310642497010, 26310642497013),
  (26628008548706, 26628008548709), (26946607481576, 26946607481579), (27266434164448, 27266434164451), (27587483528143, 27587483528146),
  (27909750564236, 27909750564239)
]

def supportGrid310SharedP77D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP77D25N64[i.val]!⟩

theorem supportGridValid310SharedP77D25N64 : supportGrid310SharedP77D25N64.Valid (77/52:ℚ) (77/52:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private theorem pairNormRect0Lower : (1296194895851/1250000000000 : ℝ) ≤ lpNorm (77/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(77/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(77/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (591286029203/5000000000000 : ℝ) ≤ (1/2 : ℝ)^(77/25 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(591286029203/5000000000000:ℚ)) (p:=(77/25:ℚ)) ⟨1, 1, -1⟩ ⟨591286029203, 312500000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (5591286029203/5000000000000 : ℝ) ≤ (1 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ) + (1/2 : ℝ)^(77/25 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (1296194895851/1250000000000 : ℝ) ≤ (5591286029203/5000000000000 : ℝ)^(25/77 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5591286029203/5000000000000:ℚ)) (y:=(1296194895851/1250000000000:ℚ)) (p:=(25/77:ℚ)) ⟨5591286029203, 5000000000000, 0⟩ ⟨1296194895851, 1250000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (77/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ) + (1/2 : ℝ)^(77/25 : ℝ))^(25/77 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(5591286029203/5000000000000 : ℝ)) mass (by norm_num : 0≤(25/77 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect0Upper : lpNorm (307/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (14302570247237/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(307/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(307/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(307/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(100/307 : ℝ) ≤ (14302570247237/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(14302570247237/10000000000000:ℚ)) (p:=(100/307:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨14302570247237, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (307/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ))^(100/307 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ) + (1 : ℝ)^(307/100 : ℝ)) mass (by norm_num : 0≤(100/307 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect0 {p : ℝ} (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (1296194895851/1250000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(14302570247237/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(307/100 : ℝ)) (b:=(77/25 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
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

theorem pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect0 {p : ℝ} (band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2375246562289/5000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (307/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(77/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1296194895851/1250000000000:ℚ), (14302570247237/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect0 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2375246562289/5000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2375246562289/5000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/14302570247237:ℚ), (1250000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2375246562289/5000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2375246562289/5000000000000 : ℝ)≤(10000000000000/14302570247237 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/14302570247237:ℚ)) (y:=(2375246562289/5000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 14302570247237, -1⟩ ⟨2375246562289, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(9276330032277/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/1296194895851:ℚ)) (y:=(9276330032277/10000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -1⟩ ⟨9276330032277, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/14302570247237:ℚ), (1250000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (280890021639/2500000000000 : ℝ)≤(5000000000000/14302570247237 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/14302570247237:ℚ)) (y:=(280890021639/2500000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 14302570247237, -2⟩ ⟨280890021639, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(9276330032277/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/1296194895851:ℚ)) (y:=(9276330032277/10000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -1⟩ ⟨9276330032277, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/14302570247237:ℚ), (1250000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(280890021639/2500000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (280890021639/2500000000000 : ℝ)≤(5000000000000/14302570247237 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/14302570247237:ℚ)) (y:=(280890021639/2500000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 14302570247237, -2⟩ ⟨280890021639, 156250000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(9276330032277/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/1296194895851:ℚ)) (y:=(9276330032277/10000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -1⟩ ⟨9276330032277, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect1Lower : (1 : ℝ) ≤ lpNorm (77/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(77/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(77/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(77/25 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ) ≤ (1 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (1 : ℝ) ≤ (1 : ℝ)^(25/77 : ℝ) := (by norm_num [Real.zero_rpow])
  have value : lpNorm (77/25 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ) + (0 : ℝ)^(77/25 : ℝ))^(25/77 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)) mass (by norm_num : 0≤(25/77 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect1 {p : ℝ} (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(14302570247237/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(307/100 : ℝ)) (b:=(77/25 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(0 : ℝ)]) (upper:=![(1 : ℝ),(1 : ℝ),(1 : ℝ)])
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
      · change |x 1|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h1.2
      · change |x 2|≤|(1 : ℝ)|
        rw [abs_of_nonneg (by positivity : 0≤(1 : ℝ))]
        exact h2.2)
  exact ⟨pairNormRect1Lower.trans bracket.1,bracket.2.trans pairNormRect0Upper⟩

theorem pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect1 {p : ℝ} (band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(2375246562289/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (307/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(77/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (14302570247237/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect1 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(2375246562289/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(2375246562289/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/14302570247237:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(2375246562289/5000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (2375246562289/5000000000000 : ℝ)≤(10000000000000/14302570247237 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/14302570247237:ℚ)) (y:=(2375246562289/5000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 14302570247237, -1⟩ ⟨2375246562289, 1250000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(207/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 0)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 0] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(207/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 1)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 1] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(207/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 2)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 2] at hUnit
    simpa only [Rat.cast_one] using hUnit

private theorem pairNormRect2Upper : lpNorm (307/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) ≤ (10720632010019/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(307/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1/2 : ℝ)^(307/100 : ℝ) ≤ (238159499511/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/2000000000000:ℚ)) (p:=(307/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (1/2 : ℝ)^(307/100 : ℝ) ≤ (238159499511/2000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/2000000000000:ℚ)) (p:=(307/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ) ≤ (12381594995111/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (12381594995111/10000000000000 : ℝ)^(100/307 : ℝ) ≤ (10720632010019/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(12381594995111/10000000000000:ℚ)) (y:=(10720632010019/10000000000000:ℚ)) (p:=(100/307:ℚ)) ⟨12381594995111, 10000000000000, 0⟩ ⟨10720632010019, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (307/100 : ℝ) (![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ))^(100/307 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ) + (1/2 : ℝ)^(307/100 : ℝ)) mass (by norm_num : 0≤(100/307 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect2 {p : ℝ} (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(10720632010019/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(307/100 : ℝ)) (b:=(77/25 : ℝ))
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
  exact ⟨pairNormRect1Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect2 {p : ℝ} (band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1/2 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (307/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(77/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1/2 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (10720632010019/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect2 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/10720632010019:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(8652499662229/10000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (8652499662229/10000000000000 : ℝ)≤(10000000000000/10720632010019 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/10720632010019:ℚ)) (y:=(8652499662229/10000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 10720632010019, -1⟩ ⟨8652499662229, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(207/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 0)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 0] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 1 ∧ x 1≤(1/2 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(207/100 : ℝ)≤(238159499511/1000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/1000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(207/100 : ℝ)≤(238159499511/1000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/1000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect3 {p : ℝ} (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1/2 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (1296194895851/1250000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(10720632010019/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(307/100 : ℝ)) (b:=(77/25 : ℝ))
    (x:=x) (lower:=![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)]) (upper:=![(1 : ℝ),(1/2 : ℝ),(1/2 : ℝ)])
    (by norm_num) ha hb
    (by
      intro j
      fin_cases j
      · simpa [h0]
      · change |(0 : ℝ)|≤|x 1|
        rw [abs_of_nonneg (by positivity : 0≤(0 : ℝ))]
        exact h1.1
      · change |(1/2 : ℝ)|≤|x 2|
        rw [abs_of_nonneg (by positivity : 0≤(1/2 : ℝ))]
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
  exact ⟨pairNormRect0Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect3 {p : ℝ} (band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1/2 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(8652499662229/10000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval),(⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (307/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(77/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1/2 : ℝ) (1 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1296194895851/1250000000000:ℚ), (10720632010019/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect3 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(8652499662229/10000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval),(⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(8652499662229/10000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/10720632010019:ℚ), (1250000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(8652499662229/10000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (8652499662229/10000000000000 : ℝ)≤(10000000000000/10720632010019 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/10720632010019:ℚ)) (y:=(8652499662229/10000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 10720632010019, -1⟩ ⟨8652499662229, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1250000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(9276330032277/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1250000000000/1296194895851:ℚ)) (y:=(9276330032277/10000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -1⟩ ⟨9276330032277, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1/2 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/10720632010019:ℚ), (625000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (409288173437/2000000000000 : ℝ)≤(5000000000000/10720632010019 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/10720632010019:ℚ)) (y:=(409288173437/2000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 10720632010019, -2⟩ ⟨409288173437, 250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (625000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(1104623058893/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(625000000000/1296194895851:ℚ)) (y:=(1104623058893/5000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -2⟩ ⟨1104623058893, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/10720632010019:ℚ), (625000000000/1296194895851:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (409288173437/2000000000000 : ℝ)≤(5000000000000/10720632010019 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/10720632010019:ℚ)) (y:=(409288173437/2000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 10720632010019, -2⟩ ⟨409288173437, 250000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (625000000000/1296194895851 : ℝ)^(207/100 : ℝ)≤(1104623058893/5000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(625000000000/1296194895851:ℚ)) (y:=(1104623058893/5000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨2500000000000, 1296194895851, -2⟩ ⟨1104623058893, 625000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect4 {p : ℝ} (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1/2 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(10720632010019/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(307/100 : ℝ)) (b:=(77/25 : ℝ))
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
  exact ⟨pairNormRect1Lower.trans bracket.1,bracket.2.trans pairNormRect2Upper⟩

theorem pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect4 {p : ℝ} (band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1/2 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (307/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(77/25 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1/2 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1/2 : ℝ) (1 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (10720632010019/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect4 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/10720632010019:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(8652499662229/10000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (8652499662229/10000000000000 : ℝ)≤(10000000000000/10720632010019 : ℝ)^(52/25 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/10720632010019:ℚ)) (y:=(8652499662229/10000000000000:ℚ)) (p:=(52/25:ℚ)) ⟨20000000000000, 10720632010019, -1⟩ ⟨8652499662229, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(207/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 0)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 0] at hUnit
    simpa only [Rat.cast_one] using hUnit
  · change (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 1 ∧ x 1≤(1/2 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(207/100 : ℝ)≤(238159499511/1000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/1000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (0 : ℝ)≤x 2 ∧ x 2≤(1/2 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(0:ℚ), (1/2:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (0 : ℝ)≤(0 : ℝ)^(52/25 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1/2 : ℝ)^(207/100 : ℝ)≤(238159499511/1000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1/2:ℚ)) (y:=(238159499511/1000000000000:ℚ)) (p:=(207/100:ℚ)) ⟨1, 1, -1⟩ ⟨238159499511, 125000000000, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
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

private def p459_supportWords : Array ℕ := #[806443713062448955845458232786825642460864199529664546248205472847188276794497712525271776154298071275806715808116771451269998378136360969089311514939772532124686115238485573097293713482543978829369647886977828548441062498958605493672551656516024769484190616914119293124464810419412969166710342113902046435334577897011857025801351307692688747564695836092416140450829918025155152390522656594027596979842612019060932,
  833007544603464325958475642570013742032419823104076272010265812198818796825359758561842104077010843846540453033896531796069656889970047544363248317068289307200089294226857301032512552140159076372645595197984338602500133348786449597323811113900581480492628231090420564327446005383955564022563825732253542250307356002639184953102357972885806821622698110797792045760298064028081780684840133977390415817137962089811457,
  2361588777990492618096008321325293786904459871293047311250489558326097900135899368369006871401434340612361602863061967376052182603769310312348105208515392495111139343161658196428111708900209277995856266204378235130829604094020856529870809668516195547906061548]

private def p459_model : ClippedChartReplay 64 42 11 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p459_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(8109847983/62500000000:ℚ),(152364919903/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p459_tree : ScopedClippedTree 42 11 :=
  .split 0 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211269101539419133255195039330170797043339719162137979534287748655042593277414426906881414896020351580131405588267585068000491907645399079225671591074691905106651094622858623761858170844656272891691393307610759718477848382276974302460546280882432 (-36986343033649479/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3186537357867074124579142917266002693946089125695343629712850612714732511849263865540508951612756736626632738247127148064024979896459363503685268477007447737374100350292409406365228200395350797637369719934228868770340170972880776653924792838021248 (-73402982202547389/20000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143263194450390002107272463020692184234833159629578947793751981145332347302488070019362609696635939249928781147431008016206119150610644786761225846091043377832159477494471203673468207630992085220549015455638822834240521581580030578783905400561794 (-452538431519146230717/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975553801553724146006872560303877233210625437862803288796566439801072828430485352264885897144867515190747649758967658045527589732432023291836705202467331281972096380904756027548557607230671796594294171211745571146091682696862325929246320393748737 (-1713572630259032283327/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1605006974063/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2985437127336752525322691016244707729381398974493304231603662418681155920467277782433755750933773097925277042341256944404712649766721553067789582366684032127911869970412902615626665697373204928689312456265426928999639768753217788282361489202643201 (-343852849367502767547/100000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3000247334377737716671643418319963627978302707586089452146973894592786266183897578081241300485586806464084910857389609210151135476089189027817507667907137232988829984092137549381244258214286934405095303752718829659208315041490691668261688776827010 (-431948303699475266121/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3053094135779967564777994580093712087678396720426451969118979336206468648065791499290556822596403668214577084319694981010861081872267507134125251148216747802185687335483920130211039318972321035821914829619278057285479436795956955927295808209977601 (-219778351748947776507/62500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128536988763099816579341529999263861186997018545254021774043936420826156731315895189202473539806040125573176314942929178091151400210448498973055582914626752678614178573406601583330471190060057084746722445120397390331410755353499042332405210579209 (-9008365525246869/2500000000000000:ℚ) true)))
  (.leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-564798993787/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2967709325371274335372457308635883072123047576386937762566122131328774754510377461492681566615603225561915394254066897815798614058143490953371727898145735500615580150984174278823855166464549421398433770547937267429304609349546723335500281851076738 (-213631892339211584529/62500000000000000000:ℚ) true))

private theorem p459_cap_checked : ∀ j,ClippedCapPowers.Valid (p459_model.capPower j) (p459_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p459_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤42) (j : Fin n) :
    Fin 42 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p459_supportThrough32 : ∀ j : Fin 32,((p459_model.core.support (p459_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p459_model.core.support (p459_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p459_supportThrough42 : ∀ j : Fin 10,((p459_model.core.support (p459_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 10,((p459_model.core.support (p459_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p459_support_checked : ∀ j,((p459_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p459_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p459_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h42 : j.val<42
  · let offset : Fin 10 := ⟨j.val-32,by omega⟩
    have atIndex : p459_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p459_supportThrough42 offset
    rwa [atIndex] at valid
  omega

private def p459_packedTree0 : ScopedClippedTree 42 11 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211269101539419133255195039330170797043339719162137979534287748655042593277414426906881414896020351580131405588267585068000491907645399079225671591074691905106651094622858623761858170844656272891691393307610759718477848382276974302460546280882432 (-36986343033649479/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3186537357867074124579142917266002693946089125695343629712850612714732511849263865540508951612756736626632738247127148064024979896459363503685268477007447737374100350292409406365228200395350797637369719934228868770340170972880776653924792838021248 (-73402982202547389/20000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143263194450390002107272463020692184234833159629578947793751981145332347302488070019362609696635939249928781147431008016206119150610644786761225846091043377832159477494471203673468207630992085220549015455638822834240521581580030578783905400561794 (-452538431519146230717/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2975553801553724146006872560303877233210625437862803288796566439801072828430485352264885897144867515190747649758967658045527589732432023291836705202467331281972096380904756027548557607230671796594294171211745571146091682696862325929246320393748737 (-1713572630259032283327/500000000000000000000:ℚ) true))

private theorem p459_packedTree0OK : p459_packedTree0.check p459_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def p459_packedTree1 : ScopedClippedTree 42 11 :=
  .leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1605006974063/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2985437127336752525322691016244707729381398974493304231603662418681155920467277782433755750933773097925277042341256944404712649766721553067789582366684032127911869970412902615626665697373204928689312456265426928999639768753217788282361489202643201 (-343852849367502767547/100000000000000000000:ℚ) true)

private theorem p459_packedTree1OK : p459_packedTree1.check p459_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p459_packedTree2 : ScopedClippedTree 42 11 :=
  .split 1 true p459_packedTree0 p459_packedTree1

private theorem p459_packedTree2OK : p459_packedTree2.check p459_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree0OK,p459_packedTree1OK⟩

private def p459_packedTree3 : ScopedClippedTree 42 11 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3000247334377737716671643418319963627978302707586089452146973894592786266183897578081241300485586806464084910857389609210151135476089189027817507667907137232988829984092137549381244258214286934405095303752718829659208315041490691668261688776827010 (-431948303699475266121/125000000000000000000:ℚ) true)

private theorem p459_packedTree3OK : p459_packedTree3.check p459_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p459_packedTree4 : ScopedClippedTree 42 11 :=
  .split 2 false p459_packedTree2 p459_packedTree3

private theorem p459_packedTree4OK : p459_packedTree4.check p459_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree2OK,p459_packedTree3OK⟩

private def p459_packedTree5 : ScopedClippedTree 42 11 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3053094135779967564777994580093712087678396720426451969118979336206468648065791499290556822596403668214577084319694981010861081872267507134125251148216747802185687335483920130211039318972321035821914829619278057285479436795956955927295808209977601 (-219778351748947776507/62500000000000000000:ℚ) true)

private theorem p459_packedTree5OK : p459_packedTree5.check p459_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p459_packedTree6 : ScopedClippedTree 42 11 :=
  .split 1 false p459_packedTree4 p459_packedTree5

private theorem p459_packedTree6OK : p459_packedTree6.check p459_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree4OK,p459_packedTree5OK⟩

private def p459_packedTree7 : ScopedClippedTree 42 11 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128536988763099816579341529999263861186997018545254021774043936420826156731315895189202473539806040125573176314942929178091151400210448498973055582914626752678614178573406601583330471190060057084746722445120397390331410755353499042332405210579209 (-9008365525246869/2500000000000000:ℚ) true)

private theorem p459_packedTree7OK : p459_packedTree7.check p459_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def p459_packedTree8 : ScopedClippedTree 42 11 :=
  .split 0 false p459_packedTree6 p459_packedTree7

private theorem p459_packedTree8OK : p459_packedTree8.check p459_model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree6OK,p459_packedTree7OK⟩

private def p459_packedTree9 : ScopedClippedTree 42 11 :=
  .leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-564798993787/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2967709325371274335372457308635883072123047576386937762566122131328774754510377461492681566615603225561915394254066897815798614058143490953371727898145735500615580150984174278823855166464549421398433770547937267429304609349546723335500281851076738 (-213631892339211584529/62500000000000000000:ℚ) true)

private theorem p459_packedTree9OK : p459_packedTree9.check p459_model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def p459_packedTree10 : ScopedClippedTree 42 11 :=
  .split 0 true p459_packedTree8 p459_packedTree9

private theorem p459_packedTree10OK : p459_packedTree10.check p459_model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p459_packedTree8OK,p459_packedTree9OK⟩

private theorem p459_tree_checked : p459_tree.check p459_model (tailRatioRanges (1:ℚ))=true := by
  rw [show p459_tree=p459_packedTree10 from rfl]
  exact p459_packedTree10OK

private theorem p459_numeric300PositiveNoncyclic307d100To77d25Diag0MinGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p459_model.core.parameters p X p459_model.core.orders p459_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p459_model.core.signs i (p459_model.core.orders i 0))
    (bank : p459_tree.BanksSound p459_model p X (tailRatioRanges (1:ℚ)))
    (ranges : (tailRatioRanges (1:ℚ)).Contains X p459_model.core.orders p459_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p459_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p459_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p459_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p459_cap_checked,fun j => Fin.elim0 j⟩ ranges p459_tree bank p459_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Diag0MinGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p459_model.core.parameters.k:ℝ) (p459_model.core.parameters.A:ℝ)
      (p459_model.core.parameters.d:ℝ) (pairOrbitRow P) p459_model.core.orders p459_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) p459_model.core.orders p459_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p459_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p459_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p459_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p459_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p459_model.core.parameters.firstTail:ℝ)+(p459_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p459_model.core.signs i (p459_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p459_numeric300PositiveNoncyclic307d100To77d25Diag0MinGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            simp only [RatioRanges.Contains] at region
            have pair0 (r : Fin 3) : (![(⟨(8652499662229/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(409288173437/2000000000000:ℚ), (1104623058893/5000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (238159499511/1000000000000:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
              fin_cases r
              · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                  orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
                have ranges := region 0
                rw [show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 0).loM=(0:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 0).hiM=(1/2:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 0).loS=(0:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 0).hiS=(1/2:ℚ) by decide +kernel] at ranges
                simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                have t := bracket 2 (0 : ℝ) (1/2 : ℝ) ranges.2.2.1 ranges.2.2.2
                have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect2 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
                rw [show e 0=0 by rw [he]; rfl] at magnitude
                have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
                  simpa only [show p459_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                    orderedOrbit_pair_orientation ordered 0 0
                exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
              · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                  orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
                have ranges := region 1
                rw [show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 1).loM=(0:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 1).hiM=(1/2:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 1).loS=(1/2:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 1).hiS=(1:ℚ) by decide +kernel] at ranges
                simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                have t := bracket 2 (1/2 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect3 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
                rw [show e 1=0 by rw [he]; rfl] at magnitude
                have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
                  simpa only [show p459_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                    orderedOrbit_pair_orientation ordered 1 0
                exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
              · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
                  orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
                have ranges := region 2
                rw [show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 2).loM=(0:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 2).hiM=(1/2:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 2).loS=(0:ℚ) by decide +kernel,
                  show (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) 2).hiS=(1:ℚ) by decide +kernel] at ranges
                simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
                have m := bracket 1 (0 : ℝ) (1/2 : ℝ) ranges.1 ranges.2.1
                have t := bracket 2 (0 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
                have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect4 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
                rw [show e 1=0 by rw [he]; rfl] at magnitude
                have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
                  simpa only [show p459_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
                    orderedOrbit_pair_orientation ordered 2 0
                exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
            have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 0 hα hβ pair0
            have level0 : (⟨(-6327754343409/10000000000000:ℚ), (2077406736891/5000000000000:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 0) :=
              RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
            have endpoint0 : (-1605006974063/2000000000000 : ℝ)≤signedCoordinatePower (1/(p-1)) (-6327754343409/10000000000000 : ℝ) := by
              rw [signedCoordinatePower_of_neg (by norm_num : (-6327754343409/10000000000000 : ℝ)<0),
                show -(-6327754343409/10000000000000 : ℝ)=(6327754343409/10000000000000 : ℝ) by norm_num,
                show (-1605006974063/2000000000000 : ℝ)=-(1605006974063/2000000000000 : ℝ) by norm_num]
              exact neg_le_neg ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(6327754343409/10000000000000 : ℝ)) (by norm_num : (6327754343409/10000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(6327754343409/10000000000000:ℚ)) (y:=(1605006974063/2000000000000:ℚ)) (p:=(25/52:ℚ)) ⟨6327754343409, 5000000000000, -1⟩ ⟨1605006974063, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
            have bound0 := coordinate_lower_of_gradient_lower hp (context.rowNonzero 0) 0
              (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.1) endpoint0
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1605006974063/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1605006974063/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun t => (-1605006974063/2000000000000:ℚ)*rowForm 0 t)-coordForm 0 0) := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
            · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    simp only [RatioRanges.Contains] at region
    have pair0 (r : Fin 3) : (![(⟨(2375246562289/5000000000000:ℚ), (9276330032277/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
      fin_cases r
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 0
        have ranges := region 0
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).loS=(1/2:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 0).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (1/2 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect0 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
        rw [show e 0=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
          simpa only [show p459_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 0 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 1
        have ranges := region 1
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).loS=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 1).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (0 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect1 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
          simpa only [show p459_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 1 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
      · obtain ⟨e,he,pos,head,ranked,bracket⟩ :=
          orderedOrbit_normalized_pair_data hp.le hk hA hd ordered 2
        have ranges := region 2
        rw [show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).loM=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).hiM=(1:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).loS=(0:ℚ) by decide +kernel,
          show (((tailRatioRanges (1:ℚ)).bisect 0 true true) 2).hiS=(1:ℚ) by decide +kernel] at ranges
        simp only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at ranges
        have m := bracket 1 (0 : ℝ) (1 : ℝ) ranges.1 ranges.2.1
        have t := bracket 2 (0 : ℝ) (1 : ℝ) ranges.2.2.1 ranges.2.2.2
        have magnitude := pairGradient300PositiveNoncyclic307d100To77d25Diag0MinRect1 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
          simpa only [show p459_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 2 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
    have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 0 hα hβ pair0
    have level0 : (⟨(-1012555690563/1250000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 0) :=
      RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
    have endpoint0 : (-564798993787/625000000000 : ℝ)≤signedCoordinatePower (1/(p-1)) (-1012555690563/1250000000000 : ℝ) := by
      rw [signedCoordinatePower_of_neg (by norm_num : (-1012555690563/1250000000000 : ℝ)<0),
        show -(-1012555690563/1250000000000 : ℝ)=(1012555690563/1250000000000 : ℝ) by norm_num,
        show (-564798993787/625000000000 : ℝ)=-(564798993787/625000000000 : ℝ) by norm_num]
      exact neg_le_neg ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(1012555690563/1250000000000 : ℝ)) (by norm_num : (1012555690563/1250000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(1012555690563/1250000000000:ℚ)) (y:=(564798993787/625000000000:ℚ)) (p:=(25/52:ℚ)) ⟨1012555690563, 625000000000, -1⟩ ⟨564798993787, 312500000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    have bound0 := coordinate_lower_of_gradient_lower hp (context.rowNonzero 0) 0
      (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.1) endpoint0
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-564798993787/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-564798993787/625000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun t => (-564798993787/625000000000:ℚ)*rowForm 0 t)-coordForm 0 0) := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_coord,dot_row,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one]; exact sub_nonpos.mpr bound0)
    · change rowOk (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 0 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Diag0MinCover {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Diag0MinGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p461_supportWords : Array ℕ := #[397211892450232637789608467308637075778170347422211816956798454026244115192839739798901675688029486330617736844567840720011202126208981060783964923072259617889456309241756837516236190188980046065044744746821131996601844375262537017887642282936372959887853801831427106428443754295536365503365946577142194136788269009606966837194216843141913234263717932385115974981489133969178646012598730533406273968291847268340213,
  971808743699689091618422603513650984955795014341306488415385059905343037401770044997398528785629500783693295031326568542717898262869853317996656700897805878221378293335224369527847915473337726915402006542174908402043253484642994948724595068156832280471480765127172364920974544016226741677374679081016317114796191260090857004608432365365380573685937462657997991805508465966346317135960338054722160965537507634175353,
  889559025526096872741348841483182408639076979480179972174109988956033016519474490709962992559483119597003717737405525083173601573655416175319558454388172065090681466151698954624325492923695747210124087172695443804036880215621255519685759468537769471269351030715934978642921749454727757372934395960414389314744265548488524774617442194818805310854516350022632864146550476867781289922774792200040673483420714860448964,
  397068792006543418514909247924377525945769483545973491274019942474128935292141814832752370889241253420951161758677027767907187014199438542227622602835625661664342074818242744299061667073715322996799233714747990740050760030312091728052278903881402829532874660211058970158175513453342178811020288416187462456553232341559750066695154518979888841314338501261234662748488125520107152073972686819725151443745992657497796,
  957329886700420011629326267098709908061524062236929287534969217473129947529191567722818684622366866891657546322499662604679084302527878800577939973655671312690479831093856836295810771448989683683459629883897785108228991316892531258486141395951310824522870910161360259580487218369756549471072626630789368260482647669753364526316946981831194143378618935480514986404468254196740471082790024968724719613842571892017053,
  417232338005558505894501509384169361785511251130606436623084138831302521571800043413312066594110753606547527224650572105481431786800863659267976743245382582232249605560615538275944230844293987048738902652070601345011700046804926759923008535525456876121054962560553777648626591733266293046996810826978804382951476230561680071309580810853862487266838032754515085363296458547958150077998622424553517527016886257995654,
  923910603809321091397239841030208163307443860817141912598772066145925770068014443448737217527948612443474562830848972950537077782147606581643952562223056055625704701205751087874079623933407616283717140370074669931408878286785640223194167490342479836890035748506271042947102671156976079646721532746415799948697566299658531798460891394281147181571878136443091471429494650229453054486275822148629871009985906817929321,
  438662253922301489867940613038674962470803639226305175048275629185257005411012296495569155668219928878489619313191538203293644239215057896456296885867822859068679593868559252073673130639176211328512810697264407529282203449833123528838213787638849044521214829503977629493752175860698517907849751178773770053479776920916151216830342322802707943643077000096067879468148048448575541815752083378174357097117618758176126,
  40143878969109193478838199]

private def p461_model : ClippedChartReplay 64 129 11 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p461_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20213559321/625000000000:ℚ),(-735982457/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982557783797/5000000000000:ℚ),(20213559321/625000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(20213559321/625000000000:ℚ),(2505831993/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩]]
  bank := ![]

private def p461_tree : ScopedClippedTree 129 11 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215019911751777061989520809478829954991698034408771637247481182039819008340423169132354423330788388771646009294847134681736768592092644126613799185378788461801174946527684837341459683338075528730912494520219588650644477946361844963070556357034240 (-115717326481102080891/31250000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213513227006191226746912674601877560532406230488473957753337258465194189708944638898060929090956494590576285432727199811910563301070820323896346475752030289065885104686984426466832845044444246315055669458468373657968764884942200368535296343310593 (-74024382339530613/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215092530596460376387427754982313113891956749114694758602990996835369316480064507246614676495264639131427018521235636243846336425406443582901555167226858027455450861644987442383409747410229984801174209899955302183520522083361797472387025570922753 (-9257595204397479/2500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213221683703272603859704806209814980930204897291069941801562838808247082276395947405935143888599726484489678763813478780461304896180171895971632673510193307788303443249767918756991825032429539886020283473004303569429137394635059426162093632291076 (-74017666655173221/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214674711770218316174740169013117862579396878787142913169338836883992696540311611843655879583178671592614352079745298967403183532610179417030741168628914261654144190777907772224353830115529290661301934815094017859397359619897339086826131606601859 (-37025568508797333/10000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215071093971935247086421657830752489919545355452588697065109473745224144684538093930320757891082576622734021035232384040496789088824700913035963632288412141844537422036069823677192599154712994555151222938961235213297740707765544989718082513035394 (-14812053473838009/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215487193700706082831187249764375905536244515002307998042621197414106718075461235754218410480134368264956112533835941304858333399480647900096558649933272110672293640759602607117171012522985873033659019390246259151369176983665898735427220485734661 (-18517462862697/5000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215266237581822560404739750144853493437760925048915261997307059854208931556691076183426144813457354507896999583311682894939402362308916821957616350039125004959322236636100509207473812840907534773364140048156387041714035838574943805991892729745666 (-462904759042561485641/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212554413415219344655986152850256367440960076912851477962159280936729667546867869444345533359136416204537069540520299079201938723623549032507680422476980069253597428904954896377938184650493308396521069130464135668706121777489338681730482677481602 (-462514344264847993811/125000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215347842617831758559972895803443328196336538238457613019391180991322002828500497156496757191339026742447431203527696231951696757121266012149240689011001240316050584942250437221303522424686388492590929354935003513764793994299273813212626411094278 (-74066642459007043/20000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212832021609850971174430513282147925397564771638635558073004466635598399632714806509634818394596120914543258265392876163440805370750211702091575341105848251480601791401915879634227782997098611390860544262135723736846157773858612034122593095942407 (-14801737871615543/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214310575669547914446978984463277619393954536565300929137503929119697170154218939931087523612211097682779136217530934942608265524274144083681435410732929728024132078022437044158093015357774083781097024429044545851524282038373643855413902023377160 (-462767202587214502821/125000000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273322913419907054905803737520016855217952763487560914595562706513948651753649847746578295438364319661984647640989878752316618957123383508693560191550669191038946725641067881171743407073964165359629101796856091766727850623238 (-74027060337003141/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215268972509617271937354478092169779490481131900224812750031860604396553899538897855418657563045668116394054349032097048118439692247969472926628094336061459311944098779594300926821132642362957174421836159292424323655037253599058412397800460157190 (-14812965074136009/4000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827308081926376676673837729149411960134525991637521566793242796515156294758179651721700744919326019723227621223166355088365613710904115008716405978050190466593896435315157695891955329930844983295840771662252342709292646564102 (-36857599796044641/10000000000000000:ℚ) true)))

private theorem p461_cap_checked : ∀ j,ClippedCapPowers.Valid (p461_model.capPower j) (p461_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p461_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤129) (j : Fin n) :
    Fin 129 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p461_supportThrough32 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough64 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough96 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough128 : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p461_model.core.support (p461_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_supportThrough129 : ∀ j : Fin 1,((p461_model.core.support (p461_supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 1,((p461_model.core.support (p461_supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p461_support_checked : ∀ j,((p461_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p461_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p461_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p461_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p461_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p461_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p461_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : p461_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p461_supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h129 : j.val<129
  · let offset : Fin 1 := ⟨j.val-128,by omega⟩
    have atIndex : p461_supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := p461_supportThrough129 offset
    rwa [atIndex] at valid
  omega

private def p461_packedTree0 : ScopedClippedTree 129 11 :=
  .leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215019911751777061989520809478829954991698034408771637247481182039819008340423169132354423330788388771646009294847134681736768592092644126613799185378788461801174946527684837341459683338075528730912494520219588650644477946361844963070556357034240 (-115717326481102080891/31250000000000000000:ℚ) true)

private theorem p461_packedTree0OK : p461_packedTree0.check p461_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p461_packedTree1 : ScopedClippedTree 129 11 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213513227006191226746912674601877560532406230488473957753337258465194189708944638898060929090956494590576285432727199811910563301070820323896346475752030289065885104686984426466832845044444246315055669458468373657968764884942200368535296343310593 (-74024382339530613/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215092530596460376387427754982313113891956749114694758602990996835369316480064507246614676495264639131427018521235636243846336425406443582901555167226858027455450861644987442383409747410229984801174209899955302183520522083361797472387025570922753 (-9257595204397479/2500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213221683703272603859704806209814980930204897291069941801562838808247082276395947405935143888599726484489678763813478780461304896180171895971632673510193307788303443249767918756991825032429539886020283473004303569429137394635059426162093632291076 (-74017666655173221/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214674711770218316174740169013117862579396878787142913169338836883992696540311611843655879583178671592614352079745298967403183532610179417030741168628914261654144190777907772224353830115529290661301934815094017859397359619897339086826131606601859 (-37025568508797333/10000000000000000:ℚ) true)))

private theorem p461_packedTree1OK : p461_packedTree1.check p461_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p461_packedTree2 : ScopedClippedTree 129 11 :=
  .split 1 false p461_packedTree0 p461_packedTree1

private theorem p461_packedTree2OK : p461_packedTree2.check p461_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree0OK,p461_packedTree1OK⟩

private def p461_packedTree3 : ScopedClippedTree 129 11 :=
  .split 1 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215071093971935247086421657830752489919545355452588697065109473745224144684538093930320757891082576622734021035232384040496789088824700913035963632288412141844537422036069823677192599154712994555151222938961235213297740707765544989718082513035394 (-14812053473838009/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215487193700706082831187249764375905536244515002307998042621197414106718075461235754218410480134368264956112533835941304858333399480647900096558649933272110672293640759602607117171012522985873033659019390246259151369176983665898735427220485734661 (-18517462862697/5000000000000:ℚ) true))

private theorem p461_packedTree3OK : p461_packedTree3.check p461_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p461_packedTree4 : ScopedClippedTree 129 11 :=
  .split 0 true p461_packedTree2 p461_packedTree3

private theorem p461_packedTree4OK : p461_packedTree4.check p461_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree2OK,p461_packedTree3OK⟩

private def p461_packedTree5 : ScopedClippedTree 129 11 :=
  .split 0 true
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215266237581822560404739750144853493437760925048915261997307059854208931556691076183426144813457354507896999583311682894939402362308916821957616350039125004959322236636100509207473812840907534773364140048156387041714035838574943805991892729745666 (-462904759042561485641/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212554413415219344655986152850256367440960076912851477962159280936729667546867869444345533359136416204537069540520299079201938723623549032507680422476980069253597428904954896377938184650493308396521069130464135668706121777489338681730482677481602 (-462514344264847993811/125000000000000000000:ℚ) true))

private theorem p461_packedTree5OK : p461_packedTree5.check p461_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p461_packedTree6 : ScopedClippedTree 129 11 :=
  .split 2 true p461_packedTree4 p461_packedTree5

private theorem p461_packedTree6OK : p461_packedTree6.check p461_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree4OK,p461_packedTree5OK⟩

private def p461_packedTree7 : ScopedClippedTree 129 11 :=
  .split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215347842617831758559972895803443328196336538238457613019391180991322002828500497156496757191339026742447431203527696231951696757121266012149240689011001240316050584942250437221303522424686388492590929354935003513764793994299273813212626411094278 (-74066642459007043/20000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212832021609850971174430513282147925397564771638635558073004466635598399632714806509634818394596120914543258265392876163440805370750211702091575341105848251480601791401915879634227782997098611390860544262135723736846157773858612034122593095942407 (-14801737871615543/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3214310575669547914446978984463277619393954536565300929137503929119697170154218939931087523612211097682779136217530934942608265524274144083681435410732929728024132078022437044158093015357774083781097024429044545851524282038373643855413902023377160 (-462767202587214502821/125000000000000000000:ℚ) true)))

private theorem p461_packedTree7OK : p461_packedTree7.check p461_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p461_packedTree8 : ScopedClippedTree 129 11 :=
  .split 1 true p461_packedTree6 p461_packedTree7

private theorem p461_packedTree8OK : p461_packedTree8.check p461_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree6OK,p461_packedTree7OK⟩

private def p461_packedTree9 : ScopedClippedTree 129 11 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273322913419907054905803737520016855217952763487560914595562706513948651753649847746578295438364319661984647640989878752316618957123383508693560191550669191038946725641067881171743407073964165359629101796856091766727850623238 (-74027060337003141/20000000000000000:ℚ) true)

private theorem p461_packedTree9OK : p461_packedTree9.check p461_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p461_packedTree10 : ScopedClippedTree 129 11 :=
  .split 2 false p461_packedTree8 p461_packedTree9

private theorem p461_packedTree10OK : p461_packedTree10.check p461_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree8OK,p461_packedTree9OK⟩

private def p461_packedTree11 : ScopedClippedTree 129 11 :=
  .split 2 false
  (.leaf (![asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3215268972509617271937354478092169779490481131900224812750031860604396553899538897855418657563045668116394054349032097048118439692247969472926628094336061459311944098779594300926821132642362957174421836159292424323655037253599058412397800460157190 (-14812965074136009/4000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827308081926376676673837729149411960134525991637521566793242796515156294758179651721700744919326019723227621223166355088365613710904115008716405978050190466593896435315157695891955329930844983295840771662252342709292646564102 (-36857599796044641/10000000000000000:ℚ) true))

private theorem p461_packedTree11OK : p461_packedTree11.check p461_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p461_packedTree12 : ScopedClippedTree 129 11 :=
  .split 1 false p461_packedTree10 p461_packedTree11

private theorem p461_packedTree12OK : p461_packedTree12.check p461_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p461_packedTree10OK,p461_packedTree11OK⟩

private theorem p461_tree_checked : p461_tree.check p461_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  rw [show p461_tree=p461_packedTree12 from rfl]
  exact p461_packedTree12OK

private theorem p461_numeric300PositiveNoncyclic307d100To77d25Diag0MaxTaekicggckaGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p461_model.core.parameters p X p461_model.core.orders p461_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p461_model.core.signs i (p461_model.core.orders i 0))
    (bank : p461_tree.BanksSound p461_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains X p461_model.core.orders p461_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p461_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p461_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p461_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p461_cap_checked,fun j => Fin.elim0 j⟩ ranges p461_tree bank p461_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Diag0MaxTaekicggckaGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p461_model.core.parameters.k:ℝ) (p461_model.core.parameters.A:ℝ)
      (p461_model.core.parameters.d:ℝ) (pairOrbitRow P) p461_model.core.orders p461_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) p461_model.core.orders p461_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p461_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p461_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p461_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p461_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p461_model.core.parameters.firstTail:ℝ)+(p461_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p461_model.core.signs i (p461_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p461_numeric300PositiveNoncyclic307d100To77d25Diag0MaxTaekicggckaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(-41/50:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(-279907/3000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (-279907/500000:ℚ) 0 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (-279907/500000:ℚ) 0 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Diag0MaxCoverTaekicggcka {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Diag0MaxTaekicggckaGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p469_supportWords : Array ℕ := #[892210057478964380450352172141012899723916681209165729230184984536015009116133913439876052424531465796745234779156343694762862818816898961517608292763755016199440098768311277386021048358135901202046478160363069055786333136073321545061866242706811113063878231199247237342515781052470318875880927929910028695517312556143044555852349786196639472370960199927141406051031874172052256506805274763710523191476869667875733,
  400648496140119035084503902756028218561297650508748945900321160801223086587658409120896009942732315131480977704900279811394846293794059170135651496417149051981947719037935580966113315742935384434781515451944984179778441819361450595051056416839153354310878225264000217278512393173764110782992369644314291276130655674296453624420700766466363539243620101357806156208103150981752125088774057893207777204549746939875164,
  142940233411009166701648892808704027711120516050659027782686184852967785882581073072958588875609233864925555202971712871663860926749437868326605302250871275559403408985402948039558865891353719889946449360905700876408551679204837790065778060512918231366089333085989940103292820214825150858034602726831293097710160213700578582341919083006847528113399393793332842579]

private def p469_model : ClippedChartReplay 64 46 10 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p469_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20213559321/625000000000:ℚ),(-735982457/31250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982557783797/5000000000000:ℚ),(20213559321/625000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(20213559321/625000000000:ℚ),(2505831993/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩]]
  bank := ![]

private def p469_tree : ScopedClippedTree 46 10 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208495702427037126797584974111019193759538767601489540562520941819733964171011736684406267563294724878722256190151821687323161648170216555734181407672114603497217731240188091918756102140767685712223960804803957959704871562009103388400199918891138 (-36954400625791821/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205098843965181592566454558819976410278670796493474671115313740320960885092661588055667405801611386629176830988047678324167412389120598156870944601653134008530598496319403054862864977761474372633582008874576780959330190000495262616269848284110976 (-73830552717729073/20000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208491300495634499349305476992087578542251800389123993493543848201164137837889649869184009561281616754138263578636483971927440963148499652774507991695757391239933609313782697717752807789494450242840980781163176260303759602615482162937862230487170 (-3695434912295091/1000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203050096530679028281612156221766280369191989680213243681430398003092819174922797219104502325913857349941329025479124022287047183014054667342703383324808387155330743381555964725930258056734978429623461126310947254422278009257347298483447675502722 (-73783358967360963/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205098843965181592566454558819976410278670796493474671115313740320960885092661588055667405801611386629176830988047678324167412869648380381350268226152431568482160540415819099711162745556395067825839208962284017251665772996070547170151035448205440 (-73830553475256913/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3198605239784811639227577753153976536043549325614646145204040413279031761944477724284644256662807591062663577940417185988002874929325828490637896027648714845068425004667792214042081894308093790922410675505374440419149449877330165384608130430513280 (-9210121473855717/2500000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3180415625725993998725553991811468119553919614801775145669307428424158137205607317266744311138496372894902219228418569607565139489551237128497738054740856068143430721850977882239155368635509085204713037131726164923710057018847173664714980077731970 (-73261966746402531/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3180415625725993998725553991811468119553919614801775145669307428424158137205607317266744311138496372894902219228418569607565139489551237128497684787803519470279434270796127738981443604080029177214556655388498302691490161456772768445071973733499010 (-73261967171063451/20000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202622041260405846681877003951543824263958447436298268415360930137028510490677102114587125107223848898129988203114786297431105047880989512461282751128758167450143778466200753910554610049974620953657510557823955289181892349021513408179959116693634 (-73773498349064809/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3165612269027961648802062246998927045708327061799212555238274679304809714463209554409322303870052023597297682947274681359370500223831851825180560175328789146788264851772835628094276355656401534582292973323789237630874860439862824203685425320358018 (-91151208719123/25000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212572958830361015282969758750744446817643583947237325969521264650281862490874952010707359984235586380984147444250102056116912008183947695479393057023819735200435969748630221579524714586046155496275499435636723254226478081584563370620849348862082 (-37001361431761143/10000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207346980659385416398530628481381082076727577646625149762940118793510105324184130541262279155621396229073117826262279271728207175387981576723169243933862627374413505409171197480840732566585161025138771770781972730172942544323876327995721022767234 (-73882339915928499/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203193693263368706137213185866400804535644514794841875936507844355947882594425142847015808702180947468376364852354994825854833875329649301153896081771804016318718871510562644180957760591108747760325828913981664659008306988433275310233117445283968 (-73786668250543673/20000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273212776875517434398967496788369415855887509911815333994164869473802281892388014074055017068668705823537398614465911619872743714032591769836069407852585181324957343771774285251909615411293575038117515248542945304512378470662 (-74027060337003141/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205740223603443885481638823306347831351681956746502157617879440853811960478811221891559719386865124157620992002834866596233383233808624820624406023701647340958137442303814489805903343355004485262373069899222627551728096489396613382600955875066118 (-7384532824479743/2000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827190885347090285621691472986248658717953900620316907669243598203409343356319127298175139674403135896232663570519647386222256360292441136458920118703583408256511820163553982896795363621426120569901867702569683944499211698438 (-36857599796044641/10000000000000000:ℚ) true)))

private theorem p469_cap_checked : ∀ j,ClippedCapPowers.Valid (p469_model.capPower j) (p469_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p469_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p469_supportThrough32 : ∀ j : Fin 32,((p469_model.core.support (p469_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p469_model.core.support (p469_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p469_supportThrough46 : ∀ j : Fin 14,((p469_model.core.support (p469_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 14,((p469_model.core.support (p469_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p469_support_checked : ∀ j,((p469_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p469_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p469_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : p469_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p469_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private def p469_packedTree0 : ScopedClippedTree 46 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208495702427037126797584974111019193759538767601489540562520941819733964171011736684406267563294724878722256190151821687323161648170216555734181407672114603497217731240188091918756102140767685712223960804803957959704871562009103388400199918891138 (-36954400625791821/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205098843965181592566454558819976410278670796493474671115313740320960885092661588055667405801611386629176830988047678324167412389120598156870944601653134008530598496319403054862864977761474372633582008874576780959330190000495262616269848284110976 (-73830552717729073/20000000000000000:ℚ) true))

private theorem p469_packedTree0OK : p469_packedTree0.check p469_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p469_packedTree1 : ScopedClippedTree 46 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208491300495634499349305476992087578542251800389123993493543848201164137837889649869184009561281616754138263578636483971927440963148499652774507991695757391239933609313782697717752807789494450242840980781163176260303759602615482162937862230487170 (-3695434912295091/1000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203050096530679028281612156221766280369191989680213243681430398003092819174922797219104502325913857349941329025479124022287047183014054667342703383324808387155330743381555964725930258056734978429623461126310947254422278009257347298483447675502722 (-73783358967360963/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205098843965181592566454558819976410278670796493474671115313740320960885092661588055667405801611386629176830988047678324167412869648380381350268226152431568482160540415819099711162745556395067825839208962284017251665772996070547170151035448205440 (-73830553475256913/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3198605239784811639227577753153976536043549325614646145204040413279031761944477724284644256662807591062663577940417185988002874929325828490637896027648714845068425004667792214042081894308093790922410675505374440419149449877330165384608130430513280 (-9210121473855717/2500000000000000:ℚ) true)))

private theorem p469_packedTree1OK : p469_packedTree1.check p469_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p469_packedTree2 : ScopedClippedTree 46 10 :=
  .split 1 false p469_packedTree0 p469_packedTree1

private theorem p469_packedTree2OK : p469_packedTree2.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree0OK,p469_packedTree1OK⟩

private def p469_packedTree3 : ScopedClippedTree 46 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3180415625725993998725553991811468119553919614801775145669307428424158137205607317266744311138496372894902219228418569607565139489551237128497738054740856068143430721850977882239155368635509085204713037131726164923710057018847173664714980077731970 (-73261966746402531/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3180415625725993998725553991811468119553919614801775145669307428424158137205607317266744311138496372894902219228418569607565139489551237128497684787803519470279434270796127738981443604080029177214556655388498302691490161456772768445071973733499010 (-73261967171063451/20000000000000000:ℚ) true))

private theorem p469_packedTree3OK : p469_packedTree3.check p469_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p469_packedTree4 : ScopedClippedTree 46 10 :=
  .split 0 true p469_packedTree2 p469_packedTree3

private theorem p469_packedTree4OK : p469_packedTree4.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree2OK,p469_packedTree3OK⟩

private def p469_packedTree5 : ScopedClippedTree 46 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3202622041260405846681877003951543824263958447436298268415360930137028510490677102114587125107223848898129988203114786297431105047880989512461282751128758167450143778466200753910554610049974620953657510557823955289181892349021513408179959116693634 (-73773498349064809/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3165612269027961648802062246998927045708327061799212555238274679304809714463209554409322303870052023597297682947274681359370500223831851825180560175328789146788264851772835628094276355656401534582292973323789237630874860439862824203685425320358018 (-91151208719123/25000000000000:ℚ) true))

private theorem p469_packedTree5OK : p469_packedTree5.check p469_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p469_packedTree6 : ScopedClippedTree 46 10 :=
  .split 2 true p469_packedTree4 p469_packedTree5

private theorem p469_packedTree6OK : p469_packedTree6.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree4OK,p469_packedTree5OK⟩

private def p469_packedTree7 : ScopedClippedTree 46 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212572958830361015282969758750744446817643583947237325969521264650281862490874952010707359984235586380984147444250102056116912008183947695479393057023819735200435969748630221579524714586046155496275499435636723254226478081584563370620849348862082 (-37001361431761143/10000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207346980659385416398530628481381082076727577646625149762940118793510105324184130541262279155621396229073117826262279271728207175387981576723169243933862627374413505409171197480840732566585161025138771770781972730172942544323876327995721022767234 (-73882339915928499/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203193693263368706137213185866400804535644514794841875936507844355947882594425142847015808702180947468376364852354994825854833875329649301153896081771804016318718871510562644180957760591108747760325828913981664659008306988433275310233117445283968 (-73786668250543673/20000000000000000:ℚ) true)))

private theorem p469_packedTree7OK : p469_packedTree7.check p469_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p469_packedTree8 : ScopedClippedTree 46 10 :=
  .split 1 true p469_packedTree6 p469_packedTree7

private theorem p469_packedTree8OK : p469_packedTree8.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree6OK,p469_packedTree7OK⟩

private def p469_packedTree9 : ScopedClippedTree 46 10 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273212776875517434398967496788369415855887509911815333994164869473802281892388014074055017068668705823537398614465911619872743714032591769836069407852585181324957343771774285251909615411293575038117515248542945304512378470662 (-74027060337003141/20000000000000000:ℚ) true)

private theorem p469_packedTree9OK : p469_packedTree9.check p469_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p469_packedTree10 : ScopedClippedTree 46 10 :=
  .split 2 false p469_packedTree8 p469_packedTree9

private theorem p469_packedTree10OK : p469_packedTree10.check p469_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree8OK,p469_packedTree9OK⟩

private def p469_packedTree11 : ScopedClippedTree 46 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205740223603443885481638823306347831351681956746502157617879440853811960478811221891559719386865124157620992002834866596233383233808624820624406023701647340958137442303814489805903343355004485262373069899222627551728096489396613382600955875066118 (-7384532824479743/2000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827190885347090285621691472986248658717953900620316907669243598203409343356319127298175139674403135896232663570519647386222256360292441136458920118703583408256511820163553982896795363621426120569901867702569683944499211698438 (-36857599796044641/10000000000000000:ℚ) true))

private theorem p469_packedTree11OK : p469_packedTree11.check p469_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p469_packedTree12 : ScopedClippedTree 46 10 :=
  .split 1 false p469_packedTree10 p469_packedTree11

private theorem p469_packedTree12OK : p469_packedTree12.check p469_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p469_packedTree10OK,p469_packedTree11OK⟩

private theorem p469_tree_checked : p469_tree.check p469_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  rw [show p469_tree=p469_packedTree12 from rfl]
  exact p469_packedTree12OK

private theorem p469_numeric300PositiveNoncyclic307d100To77d25Off02MaxTaekicggckaGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p469_model.core.parameters p X p469_model.core.orders p469_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p469_model.core.signs i (p469_model.core.orders i 0))
    (bank : p469_tree.BanksSound p469_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains X p469_model.core.orders p469_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p469_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p469_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p469_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p469_cap_checked,fun j => Fin.elim0 j⟩ ranges p469_tree bank p469_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Off02MaxTaekicggckaGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p469_model.core.parameters.k:ℝ) (p469_model.core.parameters.A:ℝ)
      (p469_model.core.parameters.d:ℝ) (pairOrbitRow P) p469_model.core.orders p469_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) p469_model.core.orders p469_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p469_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p469_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p469_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p469_model.core.parameters.firstTail:ℝ)+(p469_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p469_model.core.signs i (p469_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p469_numeric300PositiveNoncyclic307d100To77d25Off02MaxTaekicggckaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Off02MaxCoverTaekicggcka {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Off02MaxTaekicggckaGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p479_supportWords : Array ℕ := #[846098168286269162313132748472253605556895898967675092559874510444897675987421364601402094508067821074173173899553429541120595827854569330639597002503771793485230859923775190074896252418913070384371435035571692969399284304271113675350622338509418921562827043833136927888758259495375298538708395916459526769730948118856182246460420265240322142180299361129715886403869642413330026992767103503364308450262016081395831,
  882539197448967241223774126978571125899275384444083744901543656864180842872152607620461346156074423140107599581751034169933244326488183883648468311250627158722726101668804909214326639171795706130276892471873781134874988833840705985056742020588957148363793334981813470160555269380912801418069440397943115292420935903826356075351825103768375689277228251325271235841949567121424001563249092580230970614914013201275390,
  979736064534863119861792481314052755078150708634318193494443489452630716422366245644233277299172033755394084495645402033443877217963923904709035651437776764419255628089834227093496814460529566021429911094437745855258329407048355385288038321282148565185127185776563699704956038042433696279326306754809119868178972712366583556575182910663858500594906359221406510498536294538068904508896898835218095562225642277683492,
  18593374463692450434052604436807723617634969176593431517516045355604801040564611154178369468951093205897]

private def p479_model : ClippedChartReplay 64 52 11 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p479_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20213559321/625000000000:ℚ),(-735982457/31250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982557783797/5000000000000:ℚ),(20213559321/625000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(20213559321/625000000000:ℚ),(2505831993/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩]]
  bank := ![]

private def p479_tree : ScopedClippedTree 52 11 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3210491965294812600445389295658677219794984464854808536549471240978805603788611625736838073245535890375692442793269463585218065838000352649808203289443101815771275439238021525224352807241350796621325514044952303721694611110304854086494337724063874 (-73954784913159841/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207306008836327708115354105840012749147164502215277683190510110645136512559243654825295349827860252608691719266572780113699913385757753838111877624041418045448885955799076601356817835729792561352189497976209498639783251229451959383804405510692992 (-73881396392743761/20000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3210556301215317248609074504493812687171192064105546344833870412024388780689387740005333404678108166267681414012800765361390254583006960194597637652318713299019343766207070486918391339600325055684821907027582959519452932409979541974469096880222338 (-73956268471420821/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203586090284584858586213963347181319818462794587085682017195496261638810985779153216253651610171668824300288207850029002687851871502953702045987351684459044565914014736716029037943899037999929886610750295465298659443592579995899096583875297603714 (-9224463319695923/2500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208403574430752134384361331368751851750231066719042085471552135778312919279789870333599046353453607100669239177157342961740508573098032599879651820386469572493479430177043897987912262373887164662113407324433487900604668842812100508506458268598400 (-73906678009355823/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203943766746273469126008572028912479936299392298794954595727800979400222316387414319346446777677946033519023165835183986469569136557866727737128987642311624702612817318097495784270931663459753591183228582711353570548558835898465032997976812699778 (-9225493122397371/2500000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164297472025840909119310046048170946486180630049399900819328857429164417447375718234352707232286966802734659963556302912919887480877441946902856273552491714159513542018439045996979333358193105291559468682333315908575957821775573078521025701187714 (-72890680404785911/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164458311827102746354898563456495083895165092709287416286423316960027684294794523555878085470394832028876943984734614100872832602383898630878122994876383915264027435531272767978569913181012980252323311514215286799069112012081562481729742221258882 (-36447191922543823/10000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206185495895358729542266498079729492568014918914723416542291789615628449805052689079746227057499377450452321781108776230853757046858605390011590211347255648668547397248104496924240540581630618711634217553592921094630692081633009914249294656188546 (-73855585072198177/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164685962007350276679537399916628419752590008891052817124121955139554536926116627650267391233951161019292730063640249721525048370730787639564933539572938724970409680345710826505423397458060196284230030745225866901541948919482256929151641433354370 (-9112453748135469/2500000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211938507675845422296498564922756619371199087982087498719462974702435217655348351935609857900772637327835850440038749341276260402287718819678881397934869368087780023560490390304804142463415708898347430564252694789864377020023841892657201323638914 (-73988108648019221/20000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205378093116489941383346726226424933411456002645644206682932492250596026294116589464298488419542606778801407549578895707386263498476336984058626027353595297864382031608531696017180628989601277115620465243415074986268449317571461439878989640139015 (-73836986252878903/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205830111563631238524167532570481772516357137022407111127145702680768187463890319165570439721193370623257927259048336231066710825685503710149632924332119865742017158676541287558854262592975228154373861460964599405527385948089147096103269839962377 (-36923698959102701/10000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273219836910414204944277512219885277353455795397440050699382679540478331242468900847934714400059450300360940218730268487337094691192840602661025362991461712752772550420822773004242094502520547838660735285830359217828072816902 (-74027060337003141/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209519815674974613699790875818997015194205204627988894794716136857566165844377733268514185225892460720575705636967327195382735746335144209725583560878630959511343284390170103184633899178424407123168011559977760352244840038349620542517095339688198 (-73932392471254697/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827199357388966410264462935824431106250899204402861159566971674105378535272315325542666938340845320305018532762393763727250722867658029733114362141034924524243484303442030323015606752393253989798634637708853096070156721619206 (-36857599796044641/10000000000000000:ℚ) true)))

private theorem p479_cap_checked : ∀ j,ClippedCapPowers.Valid (p479_model.capPower j) (p479_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p479_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤52) (j : Fin n) :
    Fin 52 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p479_supportThrough32 : ∀ j : Fin 32,((p479_model.core.support (p479_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p479_model.core.support (p479_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p479_supportThrough52 : ∀ j : Fin 20,((p479_model.core.support (p479_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 20,((p479_model.core.support (p479_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p479_support_checked : ∀ j,((p479_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p479_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p479_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h52 : j.val<52
  · let offset : Fin 20 := ⟨j.val-32,by omega⟩
    have atIndex : p479_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p479_supportThrough52 offset
    rwa [atIndex] at valid
  omega

private def p479_packedTree0 : ScopedClippedTree 52 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3210491965294812600445389295658677219794984464854808536549471240978805603788611625736838073245535890375692442793269463585218065838000352649808203289443101815771275439238021525224352807241350796621325514044952303721694611110304854086494337724063874 (-73954784913159841/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207306008836327708115354105840012749147164502215277683190510110645136512559243654825295349827860252608691719266572780113699913385757753838111877624041418045448885955799076601356817835729792561352189497976209498639783251229451959383804405510692992 (-73881396392743761/20000000000000000:ℚ) true))

private theorem p479_packedTree0OK : p479_packedTree0.check p479_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p479_packedTree1 : ScopedClippedTree 52 11 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3210556301215317248609074504493812687171192064105546344833870412024388780689387740005333404678108166267681414012800765361390254583006960194597637652318713299019343766207070486918391339600325055684821907027582959519452932409979541974469096880222338 (-73956268471420821/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203586090284584858586213963347181319818462794587085682017195496261638810985779153216253651610171668824300288207850029002687851871502953702045987351684459044565914014736716029037943899037999929886610750295465298659443592579995899096583875297603714 (-9224463319695923/2500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208403574430752134384361331368751851750231066719042085471552135778312919279789870333599046353453607100669239177157342961740508573098032599879651820386469572493479430177043897987912262373887164662113407324433487900604668842812100508506458268598400 (-73906678009355823/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3203943766746273469126008572028912479936299392298794954595727800979400222316387414319346446777677946033519023165835183986469569136557866727737128987642311624702612817318097495784270931663459753591183228582711353570548558835898465032997976812699778 (-9225493122397371/2500000000000000:ℚ) true)))

private theorem p479_packedTree1OK : p479_packedTree1.check p479_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p479_packedTree2 : ScopedClippedTree 52 11 :=
  .split 1 false p479_packedTree0 p479_packedTree1

private theorem p479_packedTree2OK : p479_packedTree2.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree0OK,p479_packedTree1OK⟩

private def p479_packedTree3 : ScopedClippedTree 52 11 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164297472025840909119310046048170946486180630049399900819328857429164417447375718234352707232286966802734659963556302912919887480877441946902856273552491714159513542018439045996979333358193105291559468682333315908575957821775573078521025701187714 (-72890680404785911/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164458311827102746354898563456495083895165092709287416286423316960027684294794523555878085470394832028876943984734614100872832602383898630878122994876383915264027435531272767978569913181012980252323311514215286799069112012081562481729742221258882 (-36447191922543823/10000000000000000:ℚ) true))

private theorem p479_packedTree3OK : p479_packedTree3.check p479_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p479_packedTree4 : ScopedClippedTree 52 11 :=
  .split 0 true p479_packedTree2 p479_packedTree3

private theorem p479_packedTree4OK : p479_packedTree4.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree2OK,p479_packedTree3OK⟩

private def p479_packedTree5 : ScopedClippedTree 52 11 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206185495895358729542266498079729492568014918914723416542291789615628449805052689079746227057499377450452321781108776230853757046858605390011590211347255648668547397248104496924240540581630618711634217553592921094630692081633009914249294656188546 (-73855585072198177/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164685962007350276679537399916628419752590008891052817124121955139554536926116627650267391233951161019292730063640249721525048370730787639564933539572938724970409680345710826505423397458060196284230030745225866901541948919482256929151641433354370 (-9112453748135469/2500000000000000:ℚ) true))

private theorem p479_packedTree5OK : p479_packedTree5.check p479_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p479_packedTree6 : ScopedClippedTree 52 11 :=
  .split 2 true p479_packedTree4 p479_packedTree5

private theorem p479_packedTree6OK : p479_packedTree6.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree4OK,p479_packedTree5OK⟩

private def p479_packedTree7 : ScopedClippedTree 52 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211938507675845422296498564922756619371199087982087498719462974702435217655348351935609857900772637327835850440038749341276260402287718819678881397934869368087780023560490390304804142463415708898347430564252694789864377020023841892657201323638914 (-73988108648019221/20000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205378093116489941383346726226424933411456002645644206682932492250596026294116589464298488419542606778801407549578895707386263498476336984058626027353595297864382031608531696017180628989601277115620465243415074986268449317571461439878989640139015 (-73836986252878903/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3205830111563631238524167532570481772516357137022407111127145702680768187463890319165570439721193370623257927259048336231066710825685503710149632924332119865742017158676541287558854262592975228154373861460964599405527385948089147096103269839962377 (-36923698959102701/10000000000000000:ℚ) true)))

private theorem p479_packedTree7OK : p479_packedTree7.check p479_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p479_packedTree8 : ScopedClippedTree 52 11 :=
  .split 1 true p479_packedTree6 p479_packedTree7

private theorem p479_packedTree8OK : p479_packedTree8.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree6OK,p479_packedTree7OK⟩

private def p479_packedTree9 : ScopedClippedTree 52 11 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273219836910414204944277512219885277353455795397440050699382679540478331242468900847934714400059450300360940218730268487337094691192840602661025362991461712752772550420822773004242094502520547838660735285830359217828072816902 (-74027060337003141/20000000000000000:ℚ) true)

private theorem p479_packedTree9OK : p479_packedTree9.check p479_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p479_packedTree10 : ScopedClippedTree 52 11 :=
  .split 2 false p479_packedTree8 p479_packedTree9

private theorem p479_packedTree10OK : p479_packedTree10.check p479_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree8OK,p479_packedTree9OK⟩

private def p479_packedTree11 : ScopedClippedTree 52 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209519815674974613699790875818997015194205204627988894794716136857566165844377733268514185225892460720575705636967327195382735746335144209725583560878630959511343284390170103184633899178424407123168011559977760352244840038349620542517095339688198 (-73932392471254697/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827199357388966410264462935824431106250899204402861159566971674105378535272315325542666938340845320305018532762393763727250722867658029733114362141034924524243484303442030323015606752393253989798634637708853096070156721619206 (-36857599796044641/10000000000000000:ℚ) true))

private theorem p479_packedTree11OK : p479_packedTree11.check p479_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p479_packedTree12 : ScopedClippedTree 52 11 :=
  .split 1 false p479_packedTree10 p479_packedTree11

private theorem p479_packedTree12OK : p479_packedTree12.check p479_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p479_packedTree10OK,p479_packedTree11OK⟩

private theorem p479_tree_checked : p479_tree.check p479_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  rw [show p479_tree=p479_packedTree12 from rfl]
  exact p479_packedTree12OK

private theorem p479_numeric300PositiveNoncyclic307d100To77d25Off12MinTaekicggckaGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p479_model.core.parameters p X p479_model.core.orders p479_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p479_model.core.signs i (p479_model.core.orders i 0))
    (bank : p479_tree.BanksSound p479_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains X p479_model.core.orders p479_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p479_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p479_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p479_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p479_cap_checked,fun j => Fin.elim0 j⟩ ranges p479_tree bank p479_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Off12MinTaekicggckaGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p479_model.core.parameters.k:ℝ) (p479_model.core.parameters.A:ℝ)
      (p479_model.core.parameters.d:ℝ) (pairOrbitRow P) p479_model.core.orders p479_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) p479_model.core.orders p479_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p479_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p479_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p479_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p479_model.core.parameters.firstTail:ℝ)+(p479_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p479_model.core.signs i (p479_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p479_numeric300PositiveNoncyclic307d100To77d25Off12MinTaekicggckaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 2 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Off12MinCoverTaekicggcka {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Off12MinTaekicggckaGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p483_supportWords : Array ℕ := #[980010772067793667678666463349113157361610943722589520032162624210109762912907972544976205315558161593228693782796856155918639348370586081024022940160379930348631949309152384367789876361006031278085413786320255964774307630798301397547696207023067267405422594725636193351605299614301398782677426719800518010976616132391797087859222892778308577073144330074781126170858327086655197246662613931766921907302426383204644,
  400648496140119035084503903875407134034416844929596358231914012964320073451182736504056812920521405424740660668989598689884842717281216274146522724775200685473480921284632716710678003528159189246679877593589910569954044632126447399229541603771561070546307075543711971153867209679801983518784605829438015043132884892739557675202853995298477801211781733881195539634533973200600011997157174221862502354630350857956245,
  855684649658987853090343041254319593382757127338434767755545241796139536541274622332765962020768867716231726289555819586362312939478313624983218279534840033570942672011607547098378650081013031093330020880782105760832474229763260388836746286620907301465932099726960638018302831492231763508685440975478948383925107948502077749747937780379159294839657927230777939246349213744227423038150848361185267681465125914575365]

private def p483_model : ClippedChartReplay 64 48 11 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p483_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20213559321/625000000000:ℚ),(-735982457/31250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982557783797/5000000000000:ℚ),(20213559321/625000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(20213559321/625000000000:ℚ),(2505831993/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩]]
  bank := ![]

private def p483_tree : ScopedClippedTree 48 11 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213496322547726671049619213681165719845267710079056432903259395085865377405709081895669990539036561589939455517876117397775244407578701936185737753097850514252745464821380373680807937588742364791186802617393938004918288143300040778034133434401024 (-74023993671138931/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211127275998063706833949053373129227227628353918048834143805426340694871076660348848155266369372060051280092823797039619121785888670400738526015656287398008284417974957500824177268195366706808006299830553943409778504986070993368863360809530114176 (-73969420713713431/20000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3169775506351765065473836398569421710368622405767990008264497805778359553172792138001677409616856249617035583277692194665929402607845351192834673830689534832488390916974385484540149290357957791094506041644553181791414299265159879203305203538100480 (-1825421737708401/500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3192411383690744543532563717689026927594114502922120919244238129500535651106068390630204299401211151586290766840348184256621099479615915910694841463494445600769607796438071689709909764878779481492513050857338807444444265318973593833824450512716032 (-73538292982302781/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3167452901480749634579783517356341773395040274233542224270552395374773836546873948023044250327063913583670219799732756560286212561623749980546535979073794702394355898891075805808572266020972301279359062341116222056953553351651831283408140317446272 (-72963365241098883/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3190804756869460188667437088201896466000468160796295972260356215842836044952255273936212129127748572789235324027095622214991371439591977761796346145577063785614206853766689288630323976484412582818357824362767306452618287410401753047188855586427008 (-36750641768540161/10000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209172323563455219864348988398752006626582558120968375750192887004486767251445286189689044543623756336055306587385726566858531924279966175664659259278719476774809900354288709337428945116188980034349530655949425157729560163097479886261486503370882 (-73924387400193633/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3191063819648949888423413309425982611132475932041854428831215194442831482342831969924091256351851969356362096768182464728610453134213145388349607764284531860915329644799201004526570230201116170739153713341669477382915548903711734589748669243359362 (-9188406447025917/2500000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209210742787238400269056512870073177778348739330484123772519624721865139802687024617543660653895837367221788817146797160766452763143830150264552621960442153024460953436563900745890530454703923953862831045776466931463881272439407890280326444646659 (-18481317885890067/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206576486382279838807591949013652475683788961025081443133763341068583115756709736204463778101191450038754237186736770204680260455672845211818671713761307499279294646649671399010516304508732642672895386180531228857676148017888021019656131713994882 (-73864591045275653/20000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3173125558477934046732074960041103568979013675881334625767793438481639811146179758653800691451809215279736199701835987758297067785268919701406837687739234308322501506281801491797511206011729297001465947295077165530609893089804835125015742884118790 (-18273509456395761/5000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3194137748255576378031270807153283648816644119404529029925936628498700193000026172207927796307371509047949566607783366310563821339220366838355202669184325222991918639218994417851202764476155286842623486885247315089896342439788480218795222130000135 (-3678903124562961/1000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3192116688709128946181774530664416981855796759641033110393923573523531533491293726633576052435779063405871489638602337224098535403043168838293618443285032162159926025412343077338274302943129756212031740799458554547221100337532815878587899490984064 (-36765752119331521/10000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273166180645198748809013722364944760041135519852948854704575018233341083117464848520479923218253995154527857321335891273008230809827420128624436261239668002382936847766774742403342104839503273212478023799474950257919907365126 (-74027060337003141/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129601683130124882642587315555957048361453776497018259777586891675353230931391392882666417004875634871477306963353434209540915104413160303578366985852118633865112127017313087881524089160260937846924223106771513364106974580641694306639561090695430 (-72091450376030999/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827193709361048993839815479158855003873919766770401156168714273435004295286869285974941754802625085417445826338743007381016146477130032422798666796331806773394441062170239336551589637361969368270090222016855178130838991438086 (-36857599796044641/10000000000000000:ℚ) true)))

private theorem p483_cap_checked : ∀ j,ClippedCapPowers.Valid (p483_model.capPower j) (p483_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p483_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤48) (j : Fin n) :
    Fin 48 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p483_supportThrough32 : ∀ j : Fin 32,((p483_model.core.support (p483_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p483_model.core.support (p483_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p483_supportThrough48 : ∀ j : Fin 16,((p483_model.core.support (p483_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 16,((p483_model.core.support (p483_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p483_support_checked : ∀ j,((p483_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p483_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p483_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h48 : j.val<48
  · let offset : Fin 16 := ⟨j.val-32,by omega⟩
    have atIndex : p483_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p483_supportThrough48 offset
    rwa [atIndex] at valid
  omega

private def p483_packedTree0 : ScopedClippedTree 48 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3213496322547726671049619213681165719845267710079056432903259395085865377405709081895669990539036561589939455517876117397775244407578701936185737753097850514252745464821380373680807937588742364791186802617393938004918288143300040778034133434401024 (-74023993671138931/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211127275998063706833949053373129227227628353918048834143805426340694871076660348848155266369372060051280092823797039619121785888670400738526015656287398008284417974957500824177268195366706808006299830553943409778504986070993368863360809530114176 (-73969420713713431/20000000000000000:ℚ) true))

private theorem p483_packedTree0OK : p483_packedTree0.check p483_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p483_packedTree1 : ScopedClippedTree 48 11 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3169775506351765065473836398569421710368622405767990008264497805778359553172792138001677409616856249617035583277692194665929402607845351192834673830689534832488390916974385484540149290357957791094506041644553181791414299265159879203305203538100480 (-1825421737708401/500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3192411383690744543532563717689026927594114502922120919244238129500535651106068390630204299401211151586290766840348184256621099479615915910694841463494445600769607796438071689709909764878779481492513050857338807444444265318973593833824450512716032 (-73538292982302781/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3167452901480749634579783517356341773395040274233542224270552395374773836546873948023044250327063913583670219799732756560286212561623749980546535979073794702394355898891075805808572266020972301279359062341116222056953553351651831283408140317446272 (-72963365241098883/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3190804756869460188667437088201896466000468160796295972260356215842836044952255273936212129127748572789235324027095622214991371439591977761796346145577063785614206853766689288630323976484412582818357824362767306452618287410401753047188855586427008 (-36750641768540161/10000000000000000:ℚ) true)))

private theorem p483_packedTree1OK : p483_packedTree1.check p483_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p483_packedTree2 : ScopedClippedTree 48 11 :=
  .split 1 false p483_packedTree0 p483_packedTree1

private theorem p483_packedTree2OK : p483_packedTree2.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree0OK,p483_packedTree1OK⟩

private def p483_packedTree3 : ScopedClippedTree 48 11 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209172323563455219864348988398752006626582558120968375750192887004486767251445286189689044543623756336055306587385726566858531924279966175664659259278719476774809900354288709337428945116188980034349530655949425157729560163097479886261486503370882 (-73924387400193633/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3191063819648949888423413309425982611132475932041854428831215194442831482342831969924091256351851969356362096768182464728610453134213145388349607764284531860915329644799201004526570230201116170739153713341669477382915548903711734589748669243359362 (-9188406447025917/2500000000000000:ℚ) true))

private theorem p483_packedTree3OK : p483_packedTree3.check p483_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p483_packedTree4 : ScopedClippedTree 48 11 :=
  .split 0 true p483_packedTree2 p483_packedTree3

private theorem p483_packedTree4OK : p483_packedTree4.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree2OK,p483_packedTree3OK⟩

private def p483_packedTree5 : ScopedClippedTree 48 11 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3209210742787238400269056512870073177778348739330484123772519624721865139802687024617543660653895837367221788817146797160766452763143830150264552621960442153024460953436563900745890530454703923953862831045776466931463881272439407890280326444646659 (-18481317885890067/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3206576486382279838807591949013652475683788961025081443133763341068583115756709736204463778101191450038754237186736770204680260455672845211818671713761307499279294646649671399010516304508732642672895386180531228857676148017888021019656131713994882 (-73864591045275653/20000000000000000:ℚ) true))

private theorem p483_packedTree5OK : p483_packedTree5.check p483_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p483_packedTree6 : ScopedClippedTree 48 11 :=
  .split 2 true p483_packedTree4 p483_packedTree5

private theorem p483_packedTree6OK : p483_packedTree6.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree4OK,p483_packedTree5OK⟩

private def p483_packedTree7 : ScopedClippedTree 48 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3173125558477934046732074960041103568979013675881334625767793438481639811146179758653800691451809215279736199701835987758297067785268919701406837687739234308322501506281801491797511206011729297001465947295077165530609893089804835125015742884118790 (-18273509456395761/5000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3194137748255576378031270807153283648816644119404529029925936628498700193000026172207927796307371509047949566607783366310563821339220366838355202669184325222991918639218994417851202764476155286842623486885247315089896342439788480218795222130000135 (-3678903124562961/1000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3192116688709128946181774530664416981855796759641033110393923573523531533491293726633576052435779063405871489638602337224098535403043168838293618443285032162159926025412343077338274302943129756212031740799458554547221100337532815878587899490984064 (-36765752119331521/10000000000000000:ℚ) true)))

private theorem p483_packedTree7OK : p483_packedTree7.check p483_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p483_packedTree8 : ScopedClippedTree 48 11 :=
  .split 1 true p483_packedTree6 p483_packedTree7

private theorem p483_packedTree8OK : p483_packedTree8.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree6OK,p483_packedTree7OK⟩

private def p483_packedTree9 : ScopedClippedTree 48 11 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273166180645198748809013722364944760041135519852948854704575018233341083117464848520479923218253995154527857321335891273008230809827420128624436261239668002382936847766774742403342104839503273212478023799474950257919907365126 (-74027060337003141/20000000000000000:ℚ) true)

private theorem p483_packedTree9OK : p483_packedTree9.check p483_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p483_packedTree10 : ScopedClippedTree 48 11 :=
  .split 2 false p483_packedTree8 p483_packedTree9

private theorem p483_packedTree10OK : p483_packedTree10.check p483_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree8OK,p483_packedTree9OK⟩

private def p483_packedTree11 : ScopedClippedTree 48 11 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129601683130124882642587315555957048361453776497018259777586891675353230931391392882666417004875634871477306963353434209540915104413160303578366985852118633865112127017313087881524089160260937846924223106771513364106974580641694306639561090695430 (-72091450376030999/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827193709361048993839815479158855003873919766770401156168714273435004295286869285974941754802625085417445826338743007381016146477130032422798666796331806773394441062170239336551589637361969368270090222016855178130838991438086 (-36857599796044641/10000000000000000:ℚ) true))

private theorem p483_packedTree11OK : p483_packedTree11.check p483_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p483_packedTree12 : ScopedClippedTree 48 11 :=
  .split 1 false p483_packedTree10 p483_packedTree11

private theorem p483_packedTree12OK : p483_packedTree12.check p483_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p483_packedTree10OK,p483_packedTree11OK⟩

private theorem p483_tree_checked : p483_tree.check p483_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  rw [show p483_tree=p483_packedTree12 from rfl]
  exact p483_packedTree12OK

private theorem p483_numeric300PositiveNoncyclic307d100To77d25Off20MinTaekicggckaGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p483_model.core.parameters p X p483_model.core.orders p483_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p483_model.core.signs i (p483_model.core.orders i 0))
    (bank : p483_tree.BanksSound p483_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains X p483_model.core.orders p483_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p483_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p483_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p483_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p483_cap_checked,fun j => Fin.elim0 j⟩ ranges p483_tree bank p483_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Off20MinTaekicggckaGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p483_model.core.parameters.k:ℝ) (p483_model.core.parameters.A:ℝ)
      (p483_model.core.parameters.d:ℝ) (pairOrbitRow P) p483_model.core.orders p483_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) p483_model.core.orders p483_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p483_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p483_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p483_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p483_model.core.parameters.firstTail:ℝ)+(p483_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p483_model.core.signs i (p483_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p483_numeric300PositiveNoncyclic307d100To77d25Off20MinTaekicggckaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 0 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Off20MinCoverTaekicggcka {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Off20MinTaekicggckaGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p487_supportWords : Array ℕ := #[923910603809321091397239842492305700105587236706203550253892680814519556391465926580364042013747344600718270057140814368503434881211211392307495540907692931667154749716967170779191325383101284746174663787180688781553993621864911088254981801509680585741558110942580526952473165110741431680194854118014761158348953061802396541178303975418274344627088802690320368920976404126219316139288159797828135871961578155819026,
  864054771461355059068274294799449867345964431621920067213113103868162277642893266194400930501625564438254413415616625567313396064298439844069432931742281937090479517632057368488525127618985595174194798587334497556713861050451660535017609221400326981360705189755854884286873952272495968271548064574576316766958830521252007182497821999659880475942422917883540002029006346362047267662057288246551754601938947867862752,
  23877850719580418339092584285190534834192152334371162856054827051181792106599959158012221073340364990580406969710741215555910535285514363498838235082336236277514458234544112218343488021302336309335222626233036187978795795204575884811910480940944851587915344938898706827973676343886806863908578073362276876563022]

private def p487_model : ClippedChartReplay 64 44 10 0 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) p487_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20213559321/625000000000:ℚ),(-735982457/31250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982512129973/5000000000000:ℚ),(20236386233/625000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4982557783797/5000000000000:ℚ),(20213559321/625000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(20213559321/625000000000:ℚ),(2505831993/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(5445134127/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5497032411/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9930467389833/10000000000000:ℚ),(75029642579/1250000000000:ℚ),(5490787951/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(16885492799/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(16885492799/10000000000000:ℚ),(16885492799/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩]]
  bank := ![]

private def p487_tree : ScopedClippedTree 44 10 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212629741140766085579556184836602942737769828434478709940640437487561467370595335121977559766724209908109102844912129965918283768875712477251375174089952541532483413761293353036070747618468493359196373626940185268793891747100352945783426400993536 (-115631298257120708631/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3165222059948981252840232791575889188925052280821433696906877618687074002576258816677885203276760228528363825121163894284608290839018281100559210648692685919415165375688028595373923306872292506702271874725919802844849462440586276486569881251946624 (-36455989515840093/10000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208663939556810958902059501309993784028747824619210836750786691084535772209700332445676688337948382198468078003295261860509005425651324192398450646825337980355259543212990761717996496437183985958259204845748832564040668394254221266367324022825216 (-923908456515163563013/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207340312644952539713305883887740118111845220372016853392512897881570442950872679271013914805353842966414076415422380947730560231374014697544640249608029303841587483578791383810683833900064537894214501215032400513773441626368729480512977546731776 (-36941092895435161/10000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3168185184909523598330708030424437194882740281979582312597828680487016217510576529761495055889147866309549996338643565252026139947481680445228232503395433863977685780723011703234723564695255819054870637730310770353552442179721832952541747886108800 (-14596046912067107/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3168185184909523598330708030424437194882740281979582312597828680487016217510576529761495055889147866309549996338643565252026139947481680445231767875542487507980203087716285376680910583602451166789618578813331881674587188527142050322879709934465152 (-729802337428247/200000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164255666700978517836160615157525421415218830437425760624003595078326634853851601474114000461374761438487242672355808423906382546553935783540546966135190211249993689453698511475723968268283922226336873964962391900590251727772504374084397011652738 (-14577943467922651/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3166634168286731713736770080413963534484305968523090492402961046227798559137012221857385937559841587400577565286393310555656776629769737878399384151878678650305844769046706980259617038183793159451801826400844069294166221254217885640829812219687042 (-72944506296479177/20000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211587421087795486198949676031869928658779131094928768936799766104093997314084819210270182744199397010130227953939165409524334941013416386079591407464333224277875879856148194741278783465532611991015659682948545546699626237434021611671827122852101 (-1849500491634102001581/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3183322280939307617636041959228985682637934546060999849035703870033989593630438355891909060288488782743482139087036547103125514598280052760881813257719906321656986624734427460475915685391920148388959113600356380544249615038965092994322671776702594 (-4583057644816727/1250000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208539304990165069725894464290096519721716897034934210450579936876942334023529486709353132785699125973883392706877477018847651674428774600642704608954484971730983722544086205952926764056485093103863892073223093725031110977030394428959744762614022 (-923872564315025150019/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207032385822196826677197091561486343206600473053254942474728753407951896962362576405916981643355570494503072602712252045607216837739002341364782387659453673302187377551955607728028178472400680901264843914861853392324197226188666946638205390610695 (-36937546179507990347/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3183218718340147140775003389932697479095187780665013725564447857164172878168021462763972792542688906454231771703901884040115661346979236184542297312612601204307369751281079252658053655362504729066602885141916750474108524332762893450088783846858880 (-14665307707046361/4000000000000000:ℚ) true)))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273212776875517434393323983214492157438140905243879957787347055938503871406629177520031558032545432005236496726874207624303935410703893120241517827951011078456139685717324644315842057017407053577890147693046929017302714974470 (-74027060337003141/20000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207394620496876552238934501946797189850186908438159284918602115543951591620756890735279850601929427417109587014003396889738814338818787554059144811265465688117833007734002436975690100449711524789500583071093636433075487374301031447074833375723782 (-73883437110307151/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827188061333131577403567466813642313005049482514398266436089187628816236874775906563429245866787135662844463843047818802159607549170410371379514228306928821545894685002218072916855215971280624076515940670780807163782394315014 (-36857599796044641/10000000000000000:ℚ) true)))

private theorem p487_cap_checked : ∀ j,ClippedCapPowers.Valid (p487_model.capPower j) (p487_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def p487_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤44) (j : Fin n) :
    Fin 44 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p487_supportThrough32 : ∀ j : Fin 32,((p487_model.core.support (p487_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((p487_model.core.support (p487_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p487_supportThrough44 : ∀ j : Fin 12,((p487_model.core.support (p487_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 12,((p487_model.core.support (p487_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p487_support_checked : ∀ j,((p487_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p487_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p487_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h44 : j.val<44
  · let offset : Fin 12 := ⟨j.val-32,by omega⟩
    have atIndex : p487_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p487_supportThrough44 offset
    rwa [atIndex] at valid
  omega

private def p487_packedTree0 : ScopedClippedTree 44 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3212629741140766085579556184836602942737769828434478709940640437487561467370595335121977559766724209908109102844912129965918283768875712477251375174089952541532483413761293353036070747618468493359196373626940185268793891747100352945783426400993536 (-115631298257120708631/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3165222059948981252840232791575889188925052280821433696906877618687074002576258816677885203276760228528363825121163894284608290839018281100559210648692685919415165375688028595373923306872292506702271874725919802844849462440586276486569881251946624 (-36455989515840093/10000000000000000:ℚ) true))

private theorem p487_packedTree0OK : p487_packedTree0.check p487_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p487_packedTree1 : ScopedClippedTree 44 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208663939556810958902059501309993784028747824619210836750786691084535772209700332445676688337948382198468078003295261860509005425651324192398450646825337980355259543212990761717996496437183985958259204845748832564040668394254221266367324022825216 (-923908456515163563013/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207340312644952539713305883887740118111845220372016853392512897881570442950872679271013914805353842966414076415422380947730560231374014697544640249608029303841587483578791383810683833900064537894214501215032400513773441626368729480512977546731776 (-36941092895435161/10000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3168185184909523598330708030424437194882740281979582312597828680487016217510576529761495055889147866309549996338643565252026139947481680445228232503395433863977685780723011703234723564695255819054870637730310770353552442179721832952541747886108800 (-14596046912067107/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3168185184909523598330708030424437194882740281979582312597828680487016217510576529761495055889147866309549996338643565252026139947481680445231767875542487507980203087716285376680910583602451166789618578813331881674587188527142050322879709934465152 (-729802337428247/200000000000000:ℚ) true)))

private theorem p487_packedTree1OK : p487_packedTree1.check p487_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p487_packedTree2 : ScopedClippedTree 44 10 :=
  .split 1 false p487_packedTree0 p487_packedTree1

private theorem p487_packedTree2OK : p487_packedTree2.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree0OK,p487_packedTree1OK⟩

private def p487_packedTree3 : ScopedClippedTree 44 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3164255666700978517836160615157525421415218830437425760624003595078326634853851601474114000461374761438487242672355808423906382546553935783540546966135190211249993689453698511475723968268283922226336873964962391900590251727772504374084397011652738 (-14577943467922651/4000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3166634168286731713736770080413963534484305968523090492402961046227798559137012221857385937559841587400577565286393310555656776629769737878399384151878678650305844769046706980259617038183793159451801826400844069294166221254217885640829812219687042 (-72944506296479177/20000000000000000:ℚ) true))

private theorem p487_packedTree3OK : p487_packedTree3.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p487_packedTree4 : ScopedClippedTree 44 10 :=
  .split 0 true p487_packedTree2 p487_packedTree3

private theorem p487_packedTree4OK : p487_packedTree4.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree2OK,p487_packedTree3OK⟩

private def p487_packedTree5 : ScopedClippedTree 44 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3211587421087795486198949676031869928658779131094928768936799766104093997314084819210270182744199397010130227953939165409524334941013416386079591407464333224277875879856148194741278783465532611991015659682948545546699626237434021611671827122852101 (-1849500491634102001581/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3183322280939307617636041959228985682637934546060999849035703870033989593630438355891909060288488782743482139087036547103125514598280052760881813257719906321656986624734427460475915685391920148388959113600356380544249615038965092994322671776702594 (-4583057644816727/1250000000000000:ℚ) true))

private theorem p487_packedTree5OK : p487_packedTree5.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p487_packedTree6 : ScopedClippedTree 44 10 :=
  .split 2 true p487_packedTree4 p487_packedTree5

private theorem p487_packedTree6OK : p487_packedTree6.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree4OK,p487_packedTree5OK⟩

private def p487_packedTree7 : ScopedClippedTree 44 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3208539304990165069725894464290096519721716897034934210450579936876942334023529486709353132785699125973883392706877477018847651674428774600642704608954484971730983722544086205952926764056485093103863892073223093725031110977030394428959744762614022 (-923872564315025150019/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207032385822196826677197091561486343206600473053254942474728753407951896962362576405916981643355570494503072602712252045607216837739002341364782387659453673302187377551955607728028178472400680901264843914861853392324197226188666946638205390610695 (-36937546179507990347/10000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3183218718340147140775003389932697479095187780665013725564447857164172878168021462763972792542688906454231771703901884040115661346979236184542297312612601204307369751281079252658053655362504729066602885141916750474108524332762893450088783846858880 (-14665307707046361/4000000000000000:ℚ) true)))

private theorem p487_packedTree7OK : p487_packedTree7.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p487_packedTree8 : ScopedClippedTree 44 10 :=
  .split 1 true p487_packedTree6 p487_packedTree7

private theorem p487_packedTree8OK : p487_packedTree8.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree6OK,p487_packedTree7OK⟩

private def p487_packedTree9 : ScopedClippedTree 44 10 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3213629552601727146660273212776875517434393323983214492157438140905243879957787347055938503871406629177520031558032545432005236496726874207624303935410703893120241517827951011078456139685717324644315842057017407053577890147693046929017302714974470 (-74027060337003141/20000000000000000:ℚ) true)

private theorem p487_packedTree9OK : p487_packedTree9.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p487_packedTree10 : ScopedClippedTree 44 10 :=
  .split 2 false p487_packedTree8 p487_packedTree9

private theorem p487_packedTree10OK : p487_packedTree10.check p487_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree8OK,p487_packedTree9OK⟩

private def p487_packedTree11 : ScopedClippedTree 44 10 :=
  .split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3207394620496876552238934501946797189850186908438159284918602115543951591620756890735279850601929427417109587014003396889738814338818787554059144811265465688117833007734002436975690100449711524789500583071093636433075487374301031447074833375723782 (-73883437110307151/20000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3200091139079157322207827188061333131577403567466813642313005049482514398266436089187628816236874775906563429245866787135662844463843047818802159607549170410371379514228306928821545894685002218072916855215971280624076515940670780807163782394315014 (-36857599796044641/10000000000000000:ℚ) true))

private theorem p487_packedTree11OK : p487_packedTree11.check p487_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def p487_packedTree12 : ScopedClippedTree 44 10 :=
  .split 1 false p487_packedTree10 p487_packedTree11

private theorem p487_packedTree12OK : p487_packedTree12.check p487_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree10OK,p487_packedTree11OK⟩

private theorem p487_tree_checked : p487_tree.check p487_model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  rw [show p487_tree=p487_packedTree12 from rfl]
  exact p487_packedTree12OK

private theorem p487_numeric300PositiveNoncyclic307d100To77d25Off21MinTaekicggckaGrouped4Support16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p487_model.core.parameters p X p487_model.core.orders p487_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p487_model.core.signs i (p487_model.core.orders i 0))
    (bank : p487_tree.BanksSound p487_model p X (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false))
    (ranges : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains X p487_model.core.orders p487_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p487_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,p487_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p487_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p487_cap_checked,fun j => Fin.elim0 j⟩ ranges p487_tree bank p487_tree_checked

theorem exclude300PositiveNoncyclic307d100To77d25Off21MinTaekicggckaGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (p487_model.core.parameters.k:ℝ) (p487_model.core.parameters.A:ℝ)
      (p487_model.core.parameters.d:ℝ) (pairOrbitRow P) p487_model.core.orders p487_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) p487_model.core.orders p487_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p487_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p487_model.core.parameters.k := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p487_model.core.parameters.d := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)+(p487_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/52 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/207 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p487_model.core.signs i (p487_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p487_numeric300PositiveNoncyclic307d100To77d25Off21MinTaekicggckaGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j
  · constructor
    · intro region
      intro j
      let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
      change rowOk _
      fin_cases j
      · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
        have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
          congr 1
          funext i
          fin_cases i <;> decide +kernel
        rw [h]
        exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · exact fun _ j => Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic307d100To77d25Off21MinCoverTaekicggcka {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic307d100To77d25Off21MinTaekicggckaGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordered : OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ)
      (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(114314843750000000000/131968032825256793829:ℚ), (4469/4938:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(625/776:ℚ), (2000/2469:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (start : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (confined : (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have bdiag0_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Diag0MinCover P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) start
  have bdiag0_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 0+(-279907/500000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Diag0MaxCoverTaekicggcka P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff02_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Off02MaxCoverTaekicggcka P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Off12MinCoverTaekicggcka P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff20_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Off20MinCoverTaekicggcka P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic307d100To77d25Off21MinCoverTaekicggcka P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨bdiag0_min, bdiag0_max, boff02_max, boff12_min, boff20_min, boff21_min⟩

#print axioms solution
