-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_01_bounds_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:25:28.688637+00:00
-- url     : https://prove2.me/submissions/f2038d2f-7073-4698-8bcf-2c84ba3f35eb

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

def gridExponents310SharedP151D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234502594013, 10234502594016), (10470798066040, 10470798066043), (10708872646553, 10708872646556),
  (10948712876500, 10948712876503), (11190305595822, 11190305595825), (11433637932558, 11433637932561), (11678697292496, 11678697292499),
  (11925471349342, 11925471349345), (12173948035360, 12173948035363), (12424115532472, 12424115532475), (12675962263775, 12675962263778),
  (12929476885461, 12929476885464), (13184648279106, 13184648279109), (13441465544312, 13441465544315), (13699917991687, 13699917991690),
  (13959995136126, 13959995136129), (14221686690400, 14221686690403), (14484982559013, 14484982559016), (14749872832327, 14749872832330),
  (15016347780938, 15016347780941), (15284397850281, 15284397850284), (15554013655465, 15554013655468), (15825185976315, 15825185976318),
  (16097905752616, 16097905752619), (16372164079545, 16372164079548), (16647952203286, 16647952203289), (16925261516813, 16925261516816),
  (17204083555843, 17204083555846), (17484409994933, 17484409994936), (17766232643732, 17766232643735), (18049543443372, 18049543443375),
  (18334334462993, 18334334462996), (18620597896389, 18620597896392), (18908326058786, 18908326058789), (19197511383726, 19197511383729),
  (19488146420070, 19488146420073), (19780223829095, 19780223829098), (20073736381705, 20073736381708), (20368676955732, 20368676955735),
  (20665038533324, 20665038533327), (20962814198430, 20962814198433), (21261997134366, 21261997134369), (21562580621459, 21562580621462),
  (21864558034771, 21864558034774), (22167922841898, 22167922841901), (22472668600837, 22472668600840), (22778788957923, 22778788957926),
  (23086277645832, 23086277645835), (23395128481641, 23395128481644), (23705335364961, 23705335364964), (24016892276111, 24016892276114),
  (24329793274362, 24329793274365), (24644032496224, 24644032496227), (24959604153793, 24959604153796), (25276502533141, 25276502533144),
  (25594721992752, 25594721992755), (25914256962015, 25914256962018), (26235101939745, 26235101939748), (26557251492760, 26557251492763),
  (26880700254490, 26880700254493), (27205442923632, 27205442923635), (27531474262836, 27531474262839), (27858789097433, 27858789097436),
  (28187382314194, 28187382314197)
]

def supportGrid310SharedP151D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP151D50N64[i.val]!⟩

theorem supportGridValid310SharedP151D50N64 : supportGrid310SharedP151D50N64.Valid (151/101:ℚ) (151/101:ℚ) := by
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

private theorem pairNormRect0Lower : (5196222954683/5000000000000 : ℝ) ≤ lpNorm (151/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(151/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(151/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (154098860077/1250000000000 : ℝ) ≤ (1/2 : ℝ)^(151/50 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1/2:ℚ)) (y:=(154098860077/1250000000000:ℚ)) (p:=(151/50:ℚ)) ⟨1, 1, -1⟩ ⟨154098860077, 78125000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have mass : (1404098860077/1250000000000 : ℝ) ≤ (1 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ) + (1/2 : ℝ)^(151/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (5196222954683/5000000000000 : ℝ) ≤ (1404098860077/1250000000000 : ℝ)^(50/151 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1404098860077/1250000000000:ℚ)) (y:=(5196222954683/5000000000000:ℚ)) (p:=(50/151:ℚ)) ⟨1404098860077, 1250000000000, 0⟩ ⟨5196222954683, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (151/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(1/2 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ) + (1/2 : ℝ)^(151/50 : ℝ))^(50/151 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1404098860077/1250000000000 : ℝ)) mass (by norm_num : 0≤(50/151 : ℝ))
  exact cap.trans hPower
private theorem pairNormRect0Upper : lpNorm (301/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ) ≤ (14404959605209/10000000000000 : ℝ) := by
  have h0 : (1 : ℝ)^(301/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (1 : ℝ)^(301/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (1 : ℝ)^(301/100 : ℝ) ≤ (10000000000001/10000000000000 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ) ≤ (30000000000003/10000000000000 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (30000000000003/10000000000000 : ℝ)^(100/301 : ℝ) ≤ (14404959605209/10000000000000 : ℝ) := (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(30000000000003/10000000000000:ℚ)) (y:=(14404959605209/10000000000000:ℚ)) (p:=(100/301:ℚ)) ⟨30000000000003, 20000000000000, 1⟩ ⟨14404959605209, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have value : lpNorm (301/100 : ℝ) (![(1 : ℝ),(1 : ℝ),(1 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ))^(100/301 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ) + (1 : ℝ)^(301/100 : ℝ)) mass (by norm_num : 0≤(100/301 : ℝ))
  exact hPower.trans cap

private theorem pairNormRect0 {p : ℝ} (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (5196222954683/5000000000000 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(14404959605209/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(301/100 : ℝ)) (b:=(151/50 : ℝ))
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

theorem pairGradient300PositiveNoncyclic301d100To151d50Diag0MinRect0 {p : ℝ} (band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (1/2 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(4784159713073/10000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval),(⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval),(⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (301/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(151/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (1/2 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (1/2 : ℝ)=(1/2 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(5196222954683/5000000000000:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect0 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(4784159713073/10000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval),(⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval),(⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(4784159713073/10000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/14404959605209:ℚ), (5000000000000/5196222954683:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(4784159713073/10000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (4784159713073/10000000000000 : ℝ)≤(10000000000000/14404959605209 : ℝ)^(101/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/14404959605209:ℚ)) (y:=(4784159713073/10000000000000:ℚ)) (p:=(101/50:ℚ)) ⟨20000000000000, 14404959605209, -1⟩ ⟨4784159713073, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5196222954683 : ℝ)^(201/100 : ℝ)≤(9255444410807/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5196222954683:ℚ)) (y:=(9255444410807/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5196222954683, -1⟩ ⟨9255444410807, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 1) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 1 ∧ x 1≤(1 : ℝ) from ⟨hLo,h1.2⟩)
    have hRatio := normalizedPairRatio_contains hp.le 1 (nonnegative 1) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/14404959605209:ℚ), (5000000000000/5196222954683:ℚ)⟩ : RatInterval).Contains (x 1/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 1/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (589786846569/5000000000000 : ℝ)≤(5000000000000/14404959605209 : ℝ)^(101/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/14404959605209:ℚ)) (y:=(589786846569/5000000000000:ℚ)) (p:=(101/50:ℚ)) ⟨20000000000000, 14404959605209, -2⟩ ⟨589786846569, 312500000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5196222954683 : ℝ)^(201/100 : ℝ)≤(9255444410807/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5196222954683:ℚ)) (y:=(9255444410807/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5196222954683, -1⟩ ⟨9255444410807, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2
  · change (⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1))
    have hCoord : (⟨(1/2:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 2) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1/2 : ℝ)≤x 2 ∧ x 2≤(1 : ℝ) from ⟨h2.1,hHi⟩)
    have hRatio := normalizedPairRatio_contains hp.le 2 (nonnegative 2) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(5000000000000/14404959605209:ℚ), (5000000000000/5196222954683:ℚ)⟩ : RatInterval).Contains (x 2/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(589786846569/5000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 2/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (589786846569/5000000000000 : ℝ)≤(5000000000000/14404959605209 : ℝ)^(101/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(5000000000000/14404959605209:ℚ)) (y:=(589786846569/5000000000000:ℚ)) (p:=(101/50:ℚ)) ⟨20000000000000, 14404959605209, -2⟩ ⟨589786846569, 312500000000, -4⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (5000000000000/5196222954683 : ℝ)^(201/100 : ℝ)≤(9255444410807/10000000000000 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(5000000000000/5196222954683:ℚ)) (y:=(9255444410807/10000000000000:ℚ)) (p:=(201/100:ℚ)) ⟨10000000000000, 5196222954683, -1⟩ ⟨9255444410807, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    refine ⟨power.1,?_⟩
    exact power.2

private theorem pairNormRect1Lower : (1 : ℝ) ≤ lpNorm (151/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ) := by
  have h0 : (1 : ℝ) ≤ (1 : ℝ)^(151/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h1 : (0 : ℝ) ≤ (0 : ℝ)^(151/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have h2 : (0 : ℝ) ≤ (0 : ℝ)^(151/50 : ℝ) := (by norm_num [Real.zero_rpow])
  have mass : (1 : ℝ) ≤ (1 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ) := by linarith only [h0,h1,h2]
  have cap : (1 : ℝ) ≤ (1 : ℝ)^(50/151 : ℝ) := (by norm_num [Real.zero_rpow])
  have value : lpNorm (151/50 : ℝ) (![(1 : ℝ),(0 : ℝ),(0 : ℝ)] : Fin 3 → ℝ)=((1 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ) + (0 : ℝ)^(151/50 : ℝ))^(50/151 : ℝ) := by
    norm_num [lpNorm, Fin.sum_univ_three, Matrix.cons_val_two, Real.norm_eq_abs]
  rw [value]
  have hPower := Real.rpow_le_rpow (by positivity : 0≤(1 : ℝ)) mass (by norm_num : 0≤(50/151 : ℝ))
  exact cap.trans hPower

private theorem pairNormRect1 {p : ℝ} (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ))
    (x : Fin 3 → ℝ) (h0 : |x 0|=1)
    (h1 : (0 : ℝ)≤|x 1| ∧ |x 1|≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|x 2| ∧ |x 2|≤(1 : ℝ)) :
    (1 : ℝ)≤lpNorm p x ∧ lpNorm p x≤(14404959605209/10000000000000 : ℝ) := by
  have bracket := lpNorm_three_interval_of_coordinates (a:=(301/100 : ℝ)) (b:=(151/50 : ℝ))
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

theorem pairGradient300PositiveNoncyclic301d100To151d50Diag0MinRect1 {p : ℝ} (band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p)
    (v : Fin 3→ℝ) (hv : v≠0) (s : ℝ) (hs : 0<s) (e : Equiv.Perm (Fin 3))
    (h0 : |v (e 0)|/s=1)
    (h1 : (0 : ℝ)≤|v (e 1)|/s ∧ |v (e 1)|/s≤(1 : ℝ))
    (h2 : (0 : ℝ)≤|v (e 2)|/s ∧ |v (e 2)|/s≤(1 : ℝ))
    (ordered : |v (e 2)|/s≤|v (e 1)|/s) (j : Fin 3) :
    (![(⟨(4784159713073/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains |pairMinimumGradient p v (e j)| := by
  let x : Fin 3→ℝ := fun i ↦ |v (e i)|/s
  have nonnegative (i : Fin 3) : 0≤x i := div_nonneg (abs_nonneg _) hs.le
  have ha : (301/100 : ℝ)≤p := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.1
  have hb : p≤(151/50 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using band.2
  have hp : 1<p := by linarith only [ha]
  have hLo : (0 : ℝ)≤x 1 := by
    have h := max_le h1.1 (h2.1.trans ordered)
    rw [show max (0 : ℝ) (0 : ℝ)=(0 : ℝ) by norm_num] at h
    exact h
  have hHi : x 2≤(1 : ℝ) := by
    have h := le_min (ordered.trans h1.2) h2.2
    rw [show min (1 : ℝ) (1 : ℝ)=(1 : ℝ) by norm_num] at h
    exact h
  have norms : (⟨(1:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains (lpNorm p x) := by
    have result := pairNormRect1 ha hb x
      (by rwa [abs_of_nonneg (nonnegative 0)])
      (by simpa only [abs_of_nonneg (nonnegative 1)] using h1)
      (by simpa only [abs_of_nonneg (nonnegative 2)] using And.intro h2.1 hHi)
    simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using result
  have exp : (⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval).Contains (p-1) := by
    have result := RatInterval.contains_sub band (RatInterval.point_contains 1)
    simpa only [Rat.cast_one] using
      RatInterval.contains_of_endpoints (b:=(⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval)) result (by decide +kernel) (by decide +kernel)
  rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e j]
  change (![(⟨(4784159713073/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] j).Contains ((x j/lpNorm p x)^(p-1))
  fin_cases j
  · change (⟨(4784159713073/10000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1))
    have hCoord : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0) := by
      simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using (show (1 : ℝ)≤x 0 ∧ x 0≤(1 : ℝ) from ⟨h0.ge,h0.le⟩)
    have hRatio := normalizedPairRatio_contains hp.le 0 (nonnegative 0) hCoord norms
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have actual : (⟨(10000000000000/14404959605209:ℚ), (1:ℚ)⟩ : RatInterval).Contains (x 0/lpNorm p x) :=
      RatInterval.contains_of_endpoints hRatio (by decide +kernel) (by decide +kernel)
    have power : (⟨(4784159713073/10000000000000:ℚ), (10000000000001/10000000000000:ℚ)⟩ : RatInterval).Contains ((x 0/lpNorm p x)^(p-1)) := by
      apply unitRpow_contains_of_endpoints actual exp (by norm_num) (by norm_num) (by norm_num)
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (4784159713073/10000000000000 : ℝ)≤(10000000000000/14404959605209 : ℝ)^(101/50 : ℝ) from
            (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(10000000000000/14404959605209:ℚ)) (y:=(4784159713073/10000000000000:ℚ)) (p:=(101/50:ℚ)) ⟨20000000000000, 14404959605209, -1⟩ ⟨4784159713073, 2500000000000, -2⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(201/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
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
          (show (0 : ℝ)≤(0 : ℝ)^(101/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(201/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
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
          (show (0 : ℝ)≤(0 : ℝ)^(101/50 : ℝ) from
            (by norm_num [Real.zero_rpow]))
      · simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero] using
          (show (1 : ℝ)^(201/100 : ℝ)≤(10000000000001/10000000000000 : ℝ) from
            (by norm_num [Real.zero_rpow]))
    refine ⟨power.1,?_⟩
    have hUnit := pairMinimumGradient_abs_le_one hp hv (e 2)
    rw [pairMinimumGradient_abs_of_normalized_coordinates hp hs hv e 2] at hUnit
    simpa only [Rat.cast_one] using hUnit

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

private def p460_supportWords : Array ℕ := #[951550010795170137488299043874116474112963605237108520773668481517022071607509331081857668125997788910458784916244661626037623001072744811999050502014171655930507986284171317111680577389303607273379183106456546874735052929052744449690435630812153918389236954774376727348424212420526896032201950981047652297741985419308791194413277415832140161390937176946429669939510056181898175527776307230947672317437198459463020,
  563679592324071151195318588047923196847550668398801231525329942133907635868945871367813527740254853255261805034311431022010429097450490068953043684453834653590149029543457438193908090256231121663579631072054588876840308085129228002670980640173650951436598855115474110677894759026433510031181216980894700448755315133478411952696249563674564037693279882943464450919356644334636111358348925179195044153851097017313694,
  62494676538029013769670021604809535229223543037003501210504906507550140441673137539154460043957844454202416220731469234336545516732546909514810967058224486469424500836814673708472185208597482413820192268672355155210277275410402064755]

private def p460_model : ClippedChartReplay 64 41 12 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p460_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(85546871047/625000000000:ℚ),(32102385613/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(-657406520243/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(1039689850197/2500000000000:ℚ),(780506622453/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def p460_tree : ScopedClippedTree 41 12 :=
  .split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107526570176792047193318011025215500097613556884270304350126248117220464626387406773003041777337259437655793910748020257077476798398544731418286962970877867502127970218947502649842569895735136091547007498957745840949413589809852266718388204601600 (-894786810035416671/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079559979955764377375160812058980987324516972357650533828025309495315208433962841503992153562574804551091160092167742580011708284076132247037893506441670251992294240680171399018654094227129703402450048267486500146760720903285767930758117684273280 (-1773468057083353315317/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3039440777149224812417344061706610776580010322892900654206038965445794029033220803334808895930454728317797763891466042509582960301441059468887463673941546775646596201746546330385971685217512010857157376063709966667324308867247776139049878572064898 (-437591034527400837/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2924360120745289270796116710178927679191029257660249650391845707354224046450807100295118619632398912106606817294410734060983532893328697997380491710012101925597302613894192103772107072228492953328306207317224755572317016279156584764329084730085506 (-210511377808070583/62500000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2966257938261005079999466677713883072941564660706313616470393155911635375899617049230380342377723383329218502596937641986920143358014434943115978622875698773849297542447417363513076941572396450562561972125663098080622896664846519708112403254415490 (-854109660033925959/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2941166173903147107865428699168128098124346681951768472652024955351975824112424478462415161667846122020252302385535211370619635899635173786993089909553093502156871303081359900578409885372739647993726998308805573807466781404503259906612696332456064 (-21172116550233200091/6250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2903979829522887700637694602039839473860955742776675521149300583038512771310519895492832981684627647661100682116557998973587993455395026608184726367830496073629304044862327142322518180808675664399837746649514429454814571599072068341041881676775681 (-836177154144297873/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3023999400867077234456220185962343835415710986717004724231916372087531464182299758315222942717910983397490341976142674577805632627519850562071215156741897997081736015757353257375173604937385537168233948239136381312097456917057339146858088486469760 (-435367906175496213/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1832477823319/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2849016532617639898161573441240602814020364235659720054730801712779399431677026378793034564531967930012847630780764765694739504511020745205747217055244687248844201684072746931396914762463051207280615851682184771697601899618320587725894271544828034 (-656280742465830427689/200000000000000000000:ℚ) true))

private theorem p460_cap_checked : ∀ j,ClippedCapPowers.Valid (p460_model.capPower j) (p460_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p460_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤41) (j : Fin n) :
    Fin 41 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p460_supportThrough32 : ∀ j : Fin 32,((p460_model.core.support (p460_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p460_model.core.support (p460_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p460_supportThrough41 : ∀ j : Fin 9,((p460_model.core.support (p460_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 9,((p460_model.core.support (p460_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p460_support_checked : ∀ j,((p460_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p460_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p460_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h41 : j.val<41
  · let offset : Fin 9 := ⟨j.val-32,by omega⟩
    have atIndex : p460_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p460_supportThrough41 offset
    rwa [atIndex] at valid
  omega

private def p460_packedTree0 : ScopedClippedTree 41 12 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107526570176792047193318011025215500097613556884270304350126248117220464626387406773003041777337259437655793910748020257077476798398544731418286962970877867502127970218947502649842569895735136091547007498957745840949413589809852266718388204601600 (-894786810035416671/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079559979955764377375160812058980987324516972357650533828025309495315208433962841503992153562574804551091160092167742580011708284076132247037893506441670251992294240680171399018654094227129703402450048267486500146760720903285767930758117684273280 (-1773468057083353315317/500000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3039440777149224812417344061706610776580010322892900654206038965445794029033220803334808895930454728317797763891466042509582960301441059468887463673941546775646596201746546330385971685217512010857157376063709966667324308867247776139049878572064898 (-437591034527400837/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2924360120745289270796116710178927679191029257660249650391845707354224046450807100295118619632398912106606817294410734060983532893328697997380491710012101925597302613894192103772107072228492953328306207317224755572317016279156584764329084730085506 (-210511377808070583/62500000000000000:ℚ) true))

private theorem p460_packedTree0OK : p460_packedTree0.check p460_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def p460_packedTree1 : ScopedClippedTree 41 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2966257938261005079999466677713883072941564660706313616470393155911635375899617049230380342377723383329218502596937641986920143358014434943115978622875698773849297542447417363513076941572396450562561972125663098080622896664846519708112403254415490 (-854109660033925959/250000000000000000:ℚ) true)

private theorem p460_packedTree1OK : p460_packedTree1.check p460_model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p460_packedTree2 : ScopedClippedTree 41 12 :=
  .split 1 false p460_packedTree0 p460_packedTree1

private theorem p460_packedTree2OK : p460_packedTree2.check p460_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p460_packedTree0OK,p460_packedTree1OK⟩

private def p460_packedTree3 : ScopedClippedTree 41 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2941166173903147107865428699168128098124346681951768472652024955351975824112424478462415161667846122020252302385535211370619635899635173786993089909553093502156871303081359900578409885372739647993726998308805573807466781404503259906612696332456064 (-21172116550233200091/6250000000000000000:ℚ) true)

private theorem p460_packedTree3OK : p460_packedTree3.check p460_model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def p460_packedTree4 : ScopedClippedTree 41 12 :=
  .split 2 false p460_packedTree2 p460_packedTree3

private theorem p460_packedTree4OK : p460_packedTree4.check p460_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p460_packedTree2OK,p460_packedTree3OK⟩

private def p460_packedTree5 : ScopedClippedTree 41 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 2903979829522887700637694602039839473860955742776675521149300583038512771310519895492832981684627647661100682116557998973587993455395026608184726367830496073629304044862327142322518180808675664399837746649514429454814571599072068341041881676775681 (-836177154144297873/250000000000000000:ℚ) true)

private theorem p460_packedTree5OK : p460_packedTree5.check p460_model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def p460_packedTree6 : ScopedClippedTree 41 12 :=
  .split 1 true p460_packedTree4 p460_packedTree5

private theorem p460_packedTree6OK : p460_packedTree6.check p460_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p460_packedTree4OK,p460_packedTree5OK⟩

private def p460_packedTree7 : ScopedClippedTree 41 12 :=
  .leaf (![asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3023999400867077234456220185962343835415710986717004724231916372087531464182299758315222942717910983397490341976142674577805632627519850562071215156741897997081736015757353257375173604937385537168233948239136381312097456917057339146858088486469760 (-435367906175496213/125000000000000000:ℚ) true)

private theorem p460_packedTree7OK : p460_packedTree7.check p460_model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def p460_packedTree8 : ScopedClippedTree 41 12 :=
  .split 0 false p460_packedTree6 p460_packedTree7

private theorem p460_packedTree8OK : p460_packedTree8.check p460_model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p460_packedTree6OK,p460_packedTree7OK⟩

private def p460_packedTree9 : ScopedClippedTree 41 12 :=
  .leaf (![asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1832477823319/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 2 → Row 16) (decodeClippedLeaf 16 2849016532617639898161573441240602814020364235659720054730801712779399431677026378793034564531967930012847630780764765694739504511020745205747217055244687248844201684072746931396914762463051207280615851682184771697601899618320587725894271544828034 (-656280742465830427689/200000000000000000000:ℚ) true)

private theorem p460_packedTree9OK : p460_packedTree9.check p460_model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  decide +kernel

private def p460_packedTree10 : ScopedClippedTree 41 12 :=
  .split 0 true p460_packedTree8 p460_packedTree9

private theorem p460_packedTree10OK : p460_packedTree10.check p460_model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p460_packedTree8OK,p460_packedTree9OK⟩

private theorem p460_tree_checked : p460_tree.check p460_model (tailRatioRanges (1:ℚ))=true := by
  rw [show p460_tree=p460_packedTree10 from rfl]
  exact p460_packedTree10OK

private theorem p460_numeric300PositiveNoncyclic301d100To151d50Diag0MinGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p460_model.core.parameters p X p460_model.core.orders p460_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p460_model.core.signs i (p460_model.core.orders i 0))
    (bank : p460_tree.BanksSound p460_model p X (tailRatioRanges (1:ℚ)))
    (ranges : (tailRatioRanges (1:ℚ)).Contains X p460_model.core.orders p460_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p460_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p460_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p460_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p460_cap_checked,fun j => Fin.elim0 j⟩ ranges p460_tree bank p460_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Diag0MinGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p460_model.core.parameters.k:ℝ) (p460_model.core.parameters.A:ℝ)
      (p460_model.core.parameters.d:ℝ) (pairOrbitRow P) p460_model.core.orders p460_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) p460_model.core.orders p460_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p460_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p460_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p460_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p460_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p460_model.core.parameters.firstTail:ℝ)+(p460_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p460_model.core.signs i (p460_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p460_numeric300PositiveNoncyclic301d100To151d50Diag0MinGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
    have pair0 (r : Fin 3) : (![(⟨(4784159713073/10000000000000:ℚ), (9255444410807/10000000000000:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval),(⟨(0:ℚ), (1:ℚ)⟩ : RatInterval)] r).Contains (pairMinimumGradient p (P r) 0) := by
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
        have magnitude := pairGradient300PositiveNoncyclic301d100To151d50Diag0MinRect0 band (P 0) (context.pairNonzero 0) _ pos e head m t ranked 0
        rw [show e 0=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 0 0≤0 else 0≤P 0 0 := by
          simpa only [show p460_model.core.signs 0 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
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
        have magnitude := pairGradient300PositiveNoncyclic301d100To151d50Diag0MinRect1 band (P 1) (context.pairNonzero 1) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 1 0≤0 else 0≤P 1 0 := by
          simpa only [show p460_model.core.signs 1 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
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
        have magnitude := pairGradient300PositiveNoncyclic301d100To151d50Diag0MinRect1 band (P 2) (context.pairNonzero 2) _ pos e head m t ranked 1
        rw [show e 1=0 by rw [he]; rfl] at magnitude
        have orientation : if false then P 2 0≤0 else 0≤P 2 0 := by
          simpa only [show p460_model.core.signs 2 0=true from rfl,if_true,if_false,Bool.false_eq_true] using
            orderedOrbit_pair_orientation ordered 2 0
        exact pairMinimumGradient_contains_from_magnitude hp 0 false orientation magnitude
    have refined0 := stationaryRowGradientBounds_of_chart hp context ordered 0 0 hα hβ pair0
    have level0 : (⟨(-4190131402521/5000000000000:ℚ), (1:ℚ)⟩ : RatInterval).Contains (pairMinimumGradient p (pairOrbitRow P 0) 0) :=
      RatInterval.contains_of_endpoints refined0 (by decide +kernel) (by decide +kernel)
    have endpoint0 : (-1832477823319/2000000000000 : ℝ)≤signedCoordinatePower (1/(p-1)) (-4190131402521/5000000000000 : ℝ) := by
      rw [signedCoordinatePower_of_neg (by norm_num : (-4190131402521/5000000000000 : ℝ)<0),
        show -(-4190131402521/5000000000000 : ℝ)=(4190131402521/5000000000000 : ℝ) by norm_num,
        show (-1832477823319/2000000000000 : ℝ)=-(1832477823319/2000000000000 : ℝ) by norm_num]
      exact neg_le_neg ((Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(4190131402521/5000000000000 : ℝ)) (by norm_num : (4190131402521/5000000000000 : ℝ)≤1) exponentLo).trans (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(4190131402521/5000000000000:ℚ)) (y:=(1832477823319/2000000000000:ℚ)) (p:=(50/101:ℚ)) ⟨4190131402521, 2500000000000, -1⟩ ⟨1832477823319, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    have bound0 := coordinate_lower_of_gradient_lower hp (context.rowNonzero 0) 0
      (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using level0.1) endpoint0
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1832477823319/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1832477823319/2000000000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow ((fun t => (-1832477823319/2000000000000:ℚ)*rowForm 0 t)-coordForm 0 0) := by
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

theorem exclude300PositiveNoncyclic301d100To151d50Diag0MinCover {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Diag0MinGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p464_supportWords : Array ℕ := #[967182190278997938083478870731633603064619382368210718159825869650381824920229135004668818234608949394486346930912680123722307762571824136648742175965398414529949596934077214003923269426276758812594234419503595595256299829033969491282691498445547894897174875307991407918625503173607009956355475797444135064683311509210923055996247126743978789821666255212456848924698583206692672995682983848651308867395410436162391,
  402483495557888630342235296572209902158552432362428418991585383928768897791622955179676750975570799991701663530347222177402630294046566174709416480311416952658525142179303506485901984089534989097431476717423570350219182164493782941544631607526516130367824973358822306518298808683089229090597957196892065635724541020855909791744968053802715251485019700052071122321081198940216083204570566889083277245786682778350182,
  409788971556710242634950202245604201199894901597766544151719067108895426471808944637952609644458728521700413445534301721316302626246006695700255869086501705790204761803241987757919874840809660393260215053748809417242583037306567327379687290764188656333517951504844956781106200695943317861259627566603841801467060776559022337967972953241889633704921088191342188836549001720747747940848920502833894785450909074678466,
  878602725377950757356945382598798085418351577091033409084414155444555149662349300970496410682785075634131925312048221465261238710322263385829290536137712532166106847458171612766951704663756603381916568539279929730366159306888020381716615502523441695490347289989503103226878297754060124307162311924862762801554224619314374303116504730977481655593208619972770952440254582177628602495932455305404025460378001041610483,
  418857319169036859244987986596921756000097471846208319642052532908954376091277399947805770715996546933755915803142832506551746334346955421338675238507414386023997748945807195021551030360797781165449182731160571307692693606930829923868916528547523165637916600615646291852471917198002264984239467564944448022770060276912108289440683975941541844331281852963202703334773337226824093408259860050680994818883120528166319,
  848859542147756532146842738358176889262035890506032645327679618229612222547904696192095649780703337328454738740212124951744789859893410738947377020681763072735634624657674935245199124335384362358566248219709051019221248311487403485888255244891622650863918311732230863036429832612348608865355209502062522358808750824183158141010008578249317916633547696788498986260386118097420034951351082774091372808064043798776965,
  807664429238596933089348306088645354785540822394303087925463659726801155511322304287673345195894911230705512167706126433634476785302749955759045651471776830331121569154329836494811320697096648495816605096122746136959484898974459245741259922518197564210089475112350352725876423532803580335515998778703105775018510700562670379626094363172737032083758537529161656847202567242116044264245450372440791317475448562991933,
  1780770804703344843377971822352135526634936601776376]

private def p464_model : ClippedChartReplay 64 114 7 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p464_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p464_tree : ScopedClippedTree 114 7 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106323853120392170163315366746647145972235831805755101202636798915108807330096428318645121733448781446798855344603365476802629577062126799092145797187453214907778926768774426750052461417429821600431184316734668023843653347378006952264101563334785 (-89444045081447913/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107968378226833013112547613370853703577474494052836519030463848164518803242026052495040287687244869174059663560607381772354638646429597111045087076440310061578660840028571807460494229675455601748295041901599360247841729959209548093335869120839938 (-223728506944458513/62500000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106597215665209042714960249794058356157553108361830142856147695265768221868342428220568693842191828692853001403446542410449277699150078558508576872557130564433592314418549229309566136926528372632061389949339341363657509913847147132261829869883521 (-894519193307711707/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106812154942944136064001197201279891960683702958802000759310673610534448881486699006264195084547434663739579636197572003543109894532108252091155783946129140249583556796070272879003077722378704605636711153463093347352322436402349781467434532733186 (-27955657880888601/7812500000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105014812490106566253658579093142335853346784763144208443481569100828298567276414763229601558179867004661639272167880457976135616924581962337668223448794973959676840197678094335494691827879928351911298666064076721584402282890615090759418470465794 (-447031780293104473/125000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3108022060952403948669726706800112957088891593266679293874679122721084060140020163588879648549697089665212998726335244133870087491972904199501204365789307692908983067745237149479929372448303979907452015120644340714749769398217093301293143817191683 (-223732362104162821/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107363334057843461891384703927496330894466901880486384943368332652799259696174390151289402543872296454387943980469366234318113963263102740255698789349550852730304533789339718276547053765381946846140166860903594979614007508460218601049090818048259 (-894739761802082349/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094954940606195329812346191809349770460526986134803883292410213068470323216192129970251563116475063065331785782366482286167304917862300351318753689095020615735311606610413195911735630168588419611388127893801655362387194615603358719724234501783809 (-891166896458859753/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3092239235446816544880970554673953929503468700857800937244876796778657625603585134429192859744577598049885637431470121806375053903742565777246912305514079019158008743260776513999480126713161995772140650340638550255499140973900404913648460423843969 (-44519247196433459/12500000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106945931982503433663679675865994773778993086896293608003334889820882057528921514857055558983582629810902129533709196087726430048906480907419347142109713622982806974646122354487345842225827732321791575822568060261768971835584211222067434239295745 (-35784783417150541/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105890796839294903133482586969119027615500834283596662711477919751819357761869939165878289648984414519755179117168284468826180314083007750516958615616392787324521287578262794509702913306373277089781280366415188150780338688235420601634228198703363 (-894315784968720469/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098443301937983459065811790957528203180668999028720628763366661047016077529641684540799042988355639044962790616811256867244064307187519578681434832434355878611479537559328282228777167681566374623046912093562731508213733730496676553884697371869445 (-446085658974707783/125000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107503727017972598501364660580214524145719240931791663902572822044844019373849455685747836697364563814869081547906119470721071681960567863609013011362764640249675554518279090730540079512464409365919810342217914067406034823772963605350556265087237 (-894780215491802529/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107050015520291576374648540782401319468288973235273024279471853129175978197384418551196570383509143322206767988930925958522978585714397969837834332458954663902621844477262197324156276198772807562878073931596134971339033919464913942226100607254789 (-894649570244394291/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730259728530541912647642861993698771585303001435086313973188088481997426751020729729820896872291538418693141742999845195696808022797830724121586786201710370957614949909628956286828738575863826617291901249027094364643904192773 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107390995898966807941241923309360496334856962465860563825471640157303952948877920304276857881568767645162162218211033893782233902341870801547536845868857986799830489172690328349471760638729843196010468561165773920846033855319876714869839457980544 (-894747747785045117/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648811329708335096862817304776094887240862125988280326571848721315536132209864812066910816261846318012527948039108490914629833196738733274164504475939074004787748803591754531586860043389991969156741370618778713630976580714624 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107327415339472227899198491906695015478980464968263311887887787474285275418173992942451541398633617425822074100034226580161766933132963708643426371855265770089091316541968858127694692721026449405118398490514091386936891121038719096366610026332422 (-894729431752735191/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195355342099838172686321643339578364380652665872999222672344021897131554739099217264407387607690923293554624140622237620596336972251908697267043606479660992872575837796838915423462470574686802510119670359811383048614169280774 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p464_cap_checked : ∀ j,ClippedCapPowers.Valid (p464_model.capPower j) (p464_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p464_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤114) (j : Fin n) :
    Fin 114 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p464_supportThrough32 : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p464_supportThrough64 : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p464_supportThrough96 : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p464_model.core.support (p464_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p464_supportThrough114 : ∀ j : Fin 18,((p464_model.core.support (p464_supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 18,((p464_model.core.support (p464_supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p464_support_checked : ∀ j,((p464_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p464_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p464_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p464_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p464_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : p464_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p464_supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h114 : j.val<114
  · let offset : Fin 18 := ⟨j.val-96,by omega⟩
    have atIndex : p464_supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := p464_supportThrough114 offset
    rwa [atIndex] at valid
  omega

private def p464_packedTree0 : ScopedClippedTree 114 7 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106323853120392170163315366746647145972235831805755101202636798915108807330096428318645121733448781446798855344603365476802629577062126799092145797187453214907778926768774426750052461417429821600431184316734668023843653347378006952264101563334785 (-89444045081447913/25000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107968378226833013112547613370853703577474494052836519030463848164518803242026052495040287687244869174059663560607381772354638646429597111045087076440310061578660840028571807460494229675455601748295041901599360247841729959209548093335869120839938 (-223728506944458513/62500000000000000:ℚ) true))

private theorem p464_packedTree0OK : p464_packedTree0.check p464_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p464_packedTree1 : ScopedClippedTree 114 7 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106597215665209042714960249794058356157553108361830142856147695265768221868342428220568693842191828692853001403446542410449277699150078558508576872557130564433592314418549229309566136926528372632061389949339341363657509913847147132261829869883521 (-894519193307711707/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106812154942944136064001197201279891960683702958802000759310673610534448881486699006264195084547434663739579636197572003543109894532108252091155783946129140249583556796070272879003077722378704605636711153463093347352322436402349781467434532733186 (-27955657880888601/7812500000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105014812490106566253658579093142335853346784763144208443481569100828298567276414763229601558179867004661639272167880457976135616924581962337668223448794973959676840197678094335494691827879928351911298666064076721584402282890615090759418470465794 (-447031780293104473/125000000000000000:ℚ) true)))

private theorem p464_packedTree1OK : p464_packedTree1.check p464_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p464_packedTree2 : ScopedClippedTree 114 7 :=
  .split 1 false p464_packedTree0 p464_packedTree1

private theorem p464_packedTree2OK : p464_packedTree2.check p464_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree0OK,p464_packedTree1OK⟩

private def p464_packedTree3 : ScopedClippedTree 114 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3108022060952403948669726706800112957088891593266679293874679122721084060140020163588879648549697089665212998726335244133870087491972904199501204365789307692908983067745237149479929372448303979907452015120644340714749769398217093301293143817191683 (-223732362104162821/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107363334057843461891384703927496330894466901880486384943368332652799259696174390151289402543872296454387943980469366234318113963263102740255698789349550852730304533789339718276547053765381946846140166860903594979614007508460218601049090818048259 (-894739761802082349/250000000000000000:ℚ) true))

private theorem p464_packedTree3OK : p464_packedTree3.check p464_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p464_packedTree4 : ScopedClippedTree 114 7 :=
  .split 0 true p464_packedTree2 p464_packedTree3

private theorem p464_packedTree4OK : p464_packedTree4.check p464_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree2OK,p464_packedTree3OK⟩

private def p464_packedTree5 : ScopedClippedTree 114 7 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094954940606195329812346191809349770460526986134803883292410213068470323216192129970251563116475063065331785782366482286167304917862300351318753689095020615735311606610413195911735630168588419611388127893801655362387194615603358719724234501783809 (-891166896458859753/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3092239235446816544880970554673953929503468700857800937244876796778657625603585134429192859744577598049885637431470121806375053903742565777246912305514079019158008743260776513999480126713161995772140650340638550255499140973900404913648460423843969 (-44519247196433459/12500000000000000:ℚ) true))

private theorem p464_packedTree5OK : p464_packedTree5.check p464_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p464_packedTree6 : ScopedClippedTree 114 7 :=
  .split 2 true p464_packedTree4 p464_packedTree5

private theorem p464_packedTree6OK : p464_packedTree6.check p464_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree4OK,p464_packedTree5OK⟩

private def p464_packedTree7 : ScopedClippedTree 114 7 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106945931982503433663679675865994773778993086896293608003334889820882057528921514857055558983582629810902129533709196087726430048906480907419347142109713622982806974646122354487345842225827732321791575822568060261768971835584211222067434239295745 (-35784783417150541/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105890796839294903133482586969119027615500834283596662711477919751819357761869939165878289648984414519755179117168284468826180314083007750516958615616392787324521287578262794509702913306373277089781280366415188150780338688235420601634228198703363 (-894315784968720469/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098443301937983459065811790957528203180668999028720628763366661047016077529641684540799042988355639044962790616811256867244064307187519578681434832434355878611479537559328282228777167681566374623046912093562731508213733730496676553884697371869445 (-446085658974707783/125000000000000000:ℚ) true))

private theorem p464_packedTree7OK : p464_packedTree7.check p464_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p464_packedTree8 : ScopedClippedTree 114 7 :=
  .split 1 true p464_packedTree6 p464_packedTree7

private theorem p464_packedTree8OK : p464_packedTree8.check p464_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree6OK,p464_packedTree7OK⟩

private def p464_packedTree9 : ScopedClippedTree 114 7 :=
  .leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107503727017972598501364660580214524145719240931791663902572822044844019373849455685747836697364563814869081547906119470721071681960567863609013011362764640249675554518279090730540079512464409365919810342217914067406034823772963605350556265087237 (-894780215491802529/250000000000000000:ℚ) true)

private theorem p464_packedTree9OK : p464_packedTree9.check p464_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p464_packedTree10 : ScopedClippedTree 114 7 :=
  .split 1 false p464_packedTree8 p464_packedTree9

private theorem p464_packedTree10OK : p464_packedTree10.check p464_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree8OK,p464_packedTree9OK⟩

private def p464_packedTree11 : ScopedClippedTree 114 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107050015520291576374648540782401319468288973235273024279471853129175978197384418551196570383509143322206767988930925958522978585714397969837834332458954663902621844477262197324156276198772807562878073931596134971339033919464913942226100607254789 (-894649570244394291/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730259728530541912647642861993698771585303001435086313973188088481997426751020729729820896872291538418693141742999845195696808022797830724121586786201710370957614949909628956286828738575863826617291901249027094364643904192773 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p464_packedTree11OK : p464_packedTree11.check p464_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p464_packedTree12 : ScopedClippedTree 114 7 :=
  .split 2 false p464_packedTree10 p464_packedTree11

private theorem p464_packedTree12OK : p464_packedTree12.check p464_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree10OK,p464_packedTree11OK⟩

private def p464_packedTree13 : ScopedClippedTree 114 7 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107390995898966807941241923309360496334856962465860563825471640157303952948877920304276857881568767645162162218211033893782233902341870801547536845868857986799830489172690328349471760638729843196010468561165773920846033855319876714869839457980544 (-894747747785045117/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648811329708335096862817304776094887240862125988280326571848721315536132209864812066910816261846318012527948039108490914629833196738733274164504475939074004787748803591754531586860043389991969156741370618778713630976580714624 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107327415339472227899198491906695015478980464968263311887887787474285275418173992942451541398633617425822074100034226580161766933132963708643426371855265770089091316541968858127694692721026449405118398490514091386936891121038719096366610026332422 (-894729431752735191/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195355342099838172686321643339578364380652665872999222672344021897131554739099217264407387607690923293554624140622237620596336972251908697267043606479660992872575837796838915423462470574686802510119670359811383048614169280774 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p464_packedTree13OK : p464_packedTree13.check p464_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p464_packedTree14 : ScopedClippedTree 114 7 :=
  .split 0 false p464_packedTree12 p464_packedTree13

private theorem p464_packedTree14OK : p464_packedTree14.check p464_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p464_packedTree12OK,p464_packedTree13OK⟩

private theorem p464_tree_checked : p464_tree.check p464_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p464_tree=p464_packedTree14 from rfl]
  exact p464_packedTree14OK

private theorem p464_numeric300PositiveNoncyclic301d100To151d50Off01MinTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p464_model.core.parameters p X p464_model.core.orders p464_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p464_model.core.signs i (p464_model.core.orders i 0))
    (bank : p464_tree.BanksSound p464_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p464_model.core.orders p464_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p464_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p464_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p464_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p464_cap_checked,fun j => Fin.elim0 j⟩ ranges p464_tree bank p464_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off01MinTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p464_model.core.parameters.k:ℝ) (p464_model.core.parameters.A:ℝ)
      (p464_model.core.parameters.d:ℝ) (pairOrbitRow P) p464_model.core.orders p464_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p464_model.core.orders p464_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p464_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p464_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p464_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p464_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p464_model.core.parameters.firstTail:ℝ)+(p464_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p464_model.core.signs i (p464_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p464_numeric300PositiveNoncyclic301d100To151d50Off01MinTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                  · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · constructor
                  · intro region
                    intro j
                    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                    change rowOk _
                    fin_cases j
                    · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                      have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                        congr 1
                        funext i
                        fin_cases i <;> decide +kernel
                      rw [h]
                      exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                  · intro region
                    intro j
                    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                    change rowOk _
                    fin_cases j
                    · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                      have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                        congr 1
                        funext i
                        fin_cases i <;> decide +kernel
                      rw [h]
                      exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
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

theorem exclude300PositiveNoncyclic301d100To151d50Off01MinCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off01MinTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p466_supportWords : Array ℕ := #[391542935748171637756191722409129386751775572872975836095835840056338876761036768532413569505575324867725970851754771449984002897106701106049781444779436171233462087748149579387076062774558872485740194549249777230039674873145465820187109907290410513055063509449785429681212174936269255094465477123548533523818101301443327652106947376931988869452858041988902996824598083648427229117592733275424288439752282018301909,
  391825130817324934764179377493294673029893642074996508798355852815318195211123013821673866262609657495786231757021158820011447822284960432306494623042170551579651482449894628892685681859760094533538931647995678362821581419963527244659452361629327519407916955791271542119749645470931545954270844962955634555731956132881309149330892616029905612550846609843592160133507720881457871793583260678636008036421608526497761,
  441199153464753954424059364645009891677192564419290492586056836375011841848134145123629836506073225849135963731227779540611541025377789961563987741365028915573111540850246073714858905527745753630194469671131309590643078465550921840904635725770038582654266400027140854535343792240919468082562300864321180648207365830475617158836630519749594079418268401828935422761989791494802267271638095192043728466092713138578031,
  2286888779846008641895318542328178230772929411616579204057422317449211510735884784268683743586999862109005564378827768111437740685749128306507835244823932935401417915295512891253630128978842473105164050417158362387778213305658876178188757184593347754860060440]

private def p466_model : ClippedChartReplay 64 58 7 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p466_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p466_tree : ScopedClippedTree 58 7 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107418683787022000385290811197859155059747166341693301343047809721968831532379515941810239138208188868084404156766871576318971890671776534051624188317880801820269354644466372312918588790273952060166428972905170401879681554111882194067379447927040 (-223688928958898426283/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094504771491181463994156265005190131758897581651187183969412828029958555934735194651688023877070553842868403946712414173464157133920977355580181233153681500588935095856367115118404040111563135506062526587361105064088683292998798152799553093370113 (-178207451397917559/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067254003038295839908665661895245163331203726866785529554971021785385776781585504307291394321978476380899641503266759611434037531520762284873865138583601403791620278762692938924518206546023941750701226058923398368975369917208291973105426328457344 (-441595309251955513/125000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081896285512684096825955309045959781724353579922933409137149778420060363405512392749510915721810187681101065920449301886786048259832474081035428173438929233887498338835581044366889649510387309674910403236453775633760789124554906992417143090593922 (-887406749226725226309/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066990590421265778119517389818551663922008212882705847618480445115241913213333683200928248708672204092371692460975005754023270703936302852739937667886226798944804633085374493677510007083313785132869789156671998568654502962119907375683035759939714 (-441557389676434943/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105439143049192158447684520789050563709243988084631344585262191532074403020232959551748066276603643358482270503797362220332079153677366949155826865398769695664298620763927416521229041483478551026827874741336527484770964122272611553618802976903426 (-178837144759353855617/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087837460325448621986016791795600652351130268343563918530924752245549410559821133232747430488093845077046279532909217065341118132804108676764329197174123057339909941322532711079725906193032067332651228342126927509060832113964624918635884534976642 (-222279362588342859951/62500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3092676329002278150533711534494272505114904274467619927436099988828544465744692413220631838658961379133367014589480878379804131846242495589358175679748480788826699069096100396999320194998017926680208907590554829802066034519712329304903175354974466 (-11131384719746517/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3063869074071011328710982376812647469908270128455551674290472837523435005016466247191616589850695641482413775023364063687798151657046742058081622790691684808900093670143019583388817850831032243807411723542286705908340548086371179499310084643758210 (-55138497265789879/15625000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098382664681734353078212189143283454364502060881423870084253286588994513848576365585995966369623338209498975975343168308561564617293618463813172755722866831410383744871482258104851737135326349589780485766015088858744517747149379601728156008972549 (-89215385884742691/25000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083063083850712676178041751770146568699117869215872350140268740631186736074482292900953817491582771977207673753000395855706781840540901477418088015589345907314593576959168439067220909377748127213612162514540072904109088327055823540841286292807941 (-887742714349634775701/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097700860205972481318281041218079733585552397848368820530830418130312407336878174958920186415871704682045320903543931781409068599889258846369117368175779089628107114077284554313606074443511980989602392905759724663496836710496425504912593805902085 (-89195755239677259/25000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730176420118760020217687607880042655697726954007249920135836234380766722266581217130930266301645522797668693891483019165662671126052850613560680096546874964742030682571191691155351047004882690341682804311411851867448901894405 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069316607440291361797761718137974454624440292068043423589347990198521794127088802667683412594709156563079700556421693565676258221361878722278129898375948963358010371381226548016620398149484922485896548205579583172558384120006265289548115363254400 (-441892269490658211/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648681425066234518841654162111485835108884929859546241287089828583487965092416365637131661904457816659884308990053309082224606155095379506296470190761129320479751744557227589618403524536826658239421308746718393146281494511744 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3020134270672899225675952859916921033465304113102430981630627261032238895995017340088408232838181703975740344479432568304327089504052205346926829613624297577233899657528193886923169097789706533326011139643343211793864566739332906744904580043767936 (-869622889832402973/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195276269708994342578849470506600715607887868434002395573904549150359802018193285396954777496114585153130958172861440704995606028524368933735235924234050180649143912814314782729481660817582822892380289987396760346110033133830 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p466_cap_checked : ∀ j,ClippedCapPowers.Valid (p466_model.capPower j) (p466_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p466_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤58) (j : Fin n) :
    Fin 58 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p466_supportThrough32 : ∀ j : Fin 32,((p466_model.core.support (p466_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p466_model.core.support (p466_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p466_supportThrough58 : ∀ j : Fin 26,((p466_model.core.support (p466_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 26,((p466_model.core.support (p466_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p466_support_checked : ∀ j,((p466_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p466_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p466_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h58 : j.val<58
  · let offset : Fin 26 := ⟨j.val-32,by omega⟩
    have atIndex : p466_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p466_supportThrough58 offset
    rwa [atIndex] at valid
  omega

private def p466_packedTree0 : ScopedClippedTree 58 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107418683787022000385290811197859155059747166341693301343047809721968831532379515941810239138208188868084404156766871576318971890671776534051624188317880801820269354644466372312918588790273952060166428972905170401879681554111882194067379447927040 (-223688928958898426283/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094504771491181463994156265005190131758897581651187183969412828029958555934735194651688023877070553842868403946712414173464157133920977355580181233153681500588935095856367115118404040111563135506062526587361105064088683292998798152799553093370113 (-178207451397917559/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3067254003038295839908665661895245163331203726866785529554971021785385776781585504307291394321978476380899641503266759611434037531520762284873865138583601403791620278762692938924518206546023941750701226058923398368975369917208291973105426328457344 (-441595309251955513/125000000000000000:ℚ) true)))

private theorem p466_packedTree0OK : p466_packedTree0.check p466_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p466_packedTree1 : ScopedClippedTree 58 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081896285512684096825955309045959781724353579922933409137149778420060363405512392749510915721810187681101065920449301886786048259832474081035428173438929233887498338835581044366889649510387309674910403236453775633760789124554906992417143090593922 (-887406749226725226309/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3066990590421265778119517389818551663922008212882705847618480445115241913213333683200928248708672204092371692460975005754023270703936302852739937667886226798944804633085374493677510007083313785132869789156671998568654502962119907375683035759939714 (-441557389676434943/125000000000000000:ℚ) true))

private theorem p466_packedTree1OK : p466_packedTree1.check p466_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p466_packedTree2 : ScopedClippedTree 58 7 :=
  .split 0 true p466_packedTree0 p466_packedTree1

private theorem p466_packedTree2OK : p466_packedTree2.check p466_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree0OK,p466_packedTree1OK⟩

private def p466_packedTree3 : ScopedClippedTree 58 7 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105439143049192158447684520789050563709243988084631344585262191532074403020232959551748066276603643358482270503797362220332079153677366949155826865398769695664298620763927416521229041483478551026827874741336527484770964122272611553618802976903426 (-178837144759353855617/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087837460325448621986016791795600652351130268343563918530924752245549410559821133232747430488093845077046279532909217065341118132804108676764329197174123057339909941322532711079725906193032067332651228342126927509060832113964624918635884534976642 (-222279362588342859951/62500000000000000000:ℚ) true))

private theorem p466_packedTree3OK : p466_packedTree3.check p466_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p466_packedTree4 : ScopedClippedTree 58 7 :=
  .split 2 true p466_packedTree2 p466_packedTree3

private theorem p466_packedTree4OK : p466_packedTree4.check p466_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree2OK,p466_packedTree3OK⟩

private def p466_packedTree5 : ScopedClippedTree 58 7 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3092676329002278150533711534494272505114904274467619927436099988828544465744692413220631838658961379133367014589480878379804131846242495589358175679748480788826699069096100396999320194998017926680208907590554829802066034519712329304903175354974466 (-11131384719746517/3125000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3063869074071011328710982376812647469908270128455551674290472837523435005016466247191616589850695641482413775023364063687798151657046742058081622790691684808900093670143019583388817850831032243807411723542286705908340548086371179499310084643758210 (-55138497265789879/15625000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098382664681734353078212189143283454364502060881423870084253286588994513848576365585995966369623338209498975975343168308561564617293618463813172755722866831410383744871482258104851737135326349589780485766015088858744517747149379601728156008972549 (-89215385884742691/25000000000000000:ℚ) true))

private theorem p466_packedTree5OK : p466_packedTree5.check p466_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p466_packedTree6 : ScopedClippedTree 58 7 :=
  .split 1 true p466_packedTree4 p466_packedTree5

private theorem p466_packedTree6OK : p466_packedTree6.check p466_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree4OK,p466_packedTree5OK⟩

private def p466_packedTree7 : ScopedClippedTree 58 7 :=
  .leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3083063083850712676178041751770146568699117869215872350140268740631186736074482292900953817491582771977207673753000395855706781840540901477418088015589345907314593576959168439067220909377748127213612162514540072904109088327055823540841286292807941 (-887742714349634775701/250000000000000000000:ℚ) true)

private theorem p466_packedTree7OK : p466_packedTree7.check p466_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p466_packedTree8 : ScopedClippedTree 58 7 :=
  .split 1 false p466_packedTree6 p466_packedTree7

private theorem p466_packedTree8OK : p466_packedTree8.check p466_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree6OK,p466_packedTree7OK⟩

private def p466_packedTree9 : ScopedClippedTree 58 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097700860205972481318281041218079733585552397848368820530830418130312407336878174958920186415871704682045320903543931781409068599889258846369117368175779089628107114077284554313606074443511980989602392905759724663496836710496425504912593805902085 (-89195755239677259/25000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730176420118760020217687607880042655697726954007249920135836234380766722266581217130930266301645522797668693891483019165662671126052850613560680096546874964742030682571191691155351047004882690341682804311411851867448901894405 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p466_packedTree9OK : p466_packedTree9.check p466_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p466_packedTree10 : ScopedClippedTree 58 7 :=
  .split 2 false p466_packedTree8 p466_packedTree9

private theorem p466_packedTree10OK : p466_packedTree10.check p466_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree8OK,p466_packedTree9OK⟩

private def p466_packedTree11 : ScopedClippedTree 58 7 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069316607440291361797761718137974454624440292068043423589347990198521794127088802667683412594709156563079700556421693565676258221361878722278129898375948963358010371381226548016620398149484922485896548205579583172558384120006265289548115363254400 (-441892269490658211/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648681425066234518841654162111485835108884929859546241287089828583487965092416365637131661904457816659884308990053309082224606155095379506296470190761129320479751744557227589618403524536826658239421308746718393146281494511744 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3020134270672899225675952859916921033465304113102430981630627261032238895995017340088408232838181703975740344479432568304327089504052205346926829613624297577233899657528193886923169097789706533326011139643343211793864566739332906744904580043767936 (-869622889832402973/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195276269708994342578849470506600715607887868434002395573904549150359802018193285396954777496114585153130958172861440704995606028524368933735235924234050180649143912814314782729481660817582822892380289987396760346110033133830 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p466_packedTree11OK : p466_packedTree11.check p466_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p466_packedTree12 : ScopedClippedTree 58 7 :=
  .split 0 false p466_packedTree10 p466_packedTree11

private theorem p466_packedTree12OK : p466_packedTree12.check p466_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p466_packedTree10OK,p466_packedTree11OK⟩

private theorem p466_tree_checked : p466_tree.check p466_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p466_tree=p466_packedTree12 from rfl]
  exact p466_packedTree12OK

private theorem p466_numeric300PositiveNoncyclic301d100To151d50Off01MaxTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p466_model.core.parameters p X p466_model.core.orders p466_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p466_model.core.signs i (p466_model.core.orders i 0))
    (bank : p466_tree.BanksSound p466_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p466_model.core.orders p466_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p466_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p466_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p466_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p466_cap_checked,fun j => Fin.elim0 j⟩ ranges p466_tree bank p466_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off01MaxTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p466_model.core.parameters.k:ℝ) (p466_model.core.parameters.A:ℝ)
      (p466_model.core.parameters.d:ℝ) (pairOrbitRow P) p466_model.core.orders p466_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p466_model.core.orders p466_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p466_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p466_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p466_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p466_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p466_model.core.parameters.firstTail:ℝ)+(p466_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p466_model.core.signs i (p466_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p466_numeric300PositiveNoncyclic301d100To151d50Off01MaxTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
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

theorem exclude300PositiveNoncyclic301d100To151d50Off01MaxCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off01MaxTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p468_supportWords : Array ℕ := #[878602725377950757356945383526863350770215489738620090012252566780393394468424365285864098762529295399852349177944876528860757559407493540900596442729723779133391572845072073225912281874279920699842728230167827505692812212568302235607888494853357975570772726404025525610429540994210518387719588072874772424562753686957005451243582073919945524183896145857737241174530746707521628416723982391906132056617563936243466,
  967823691004220080708780247301823577141653841436585783562730959085508091591387312288585449813860744368772633482676192014067046832854344612057148149995869143940503196853417360653362966475516804586858017894194686037346835572614956218956693280183331671156966460791570945923348842383964075995248358075376856228050990600573136806312453168901594401206584474198629946397543574430682348551666682087077333318448951784747217,
  423158042488190099757908273409571087035695305014940760435822942264224034025778908737361694291502237703457788019612518263357536650945499265728869136586842599676320237044098086392803776188647392544755274456102621064983669945209276110681586177148665835641042400561112843431985232258515191612651565295979293224060149155773238005710104454328233361310527395539308517341727920581354082689370139065453543327219555833882070,
  848859542147756532146842738358176889262035890506032645327679618229612222547905894886819348168888848200722259508128068205526898085416379306417418188302185536760054194931655823386568512805513057518881620504422099861833052471597088997467479578735520527345869204119247222414276140497921169767988830607857489092191749660348679846401254711297591459956600462899895313377756512077141874281484727191640031621317907595639270,
  6340787213703956295053794926393561635372534584987209093013071427488893429608008263178279569927400396653008163111327258427576562978397341297266912523278312974296862091282152801504822659476909113611595585176785078014278712511050345729953679577218730724490446922940629660015334234730464894496479802435972723658909164376804465251561246864128200647219092308585362868648338746024937930968875837]

private def p468_model : ClippedChartReplay 64 79 9 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p468_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980940340167/5000000000000:ℚ),(44526889039/1250000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9712035384269/10000000000000:ℚ),(85546871047/625000000000:ℚ),(23566225567/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p468_tree : ScopedClippedTree 79 9 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105887983770706053595696272538218035049666628471977377910030095359338653042112292840516276852200499870525483904897919249772604507339590584869909292026110198436121902118332019690318790503525981895256261559226603910756558498840851637280803168899203 (-223578739108007727/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106539209149029366866173914734650235719182659330102637997106193533590977482064302334618793656765725650847774408861031412407388993421245004991692043803694012178356478127927579604620955258564315386235053221487861676365248004677969000949226573947009 (-447251238601410423/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106652695629045406790166390898667489065734832857311960303251873194013858114973924292517914735989969938668522746958323789747176151029190850223246929535373221807627960788445621213805454922757454431526809779703764450795700784523100787524163204784259 (-447267577609648239/125000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107991924652799230873694333481761997759466801088294801392505845107755979106696053355647808885806284682151150780030922493571901634391018116096238035830899652841884749560708301847459340127051264798687219755702480082839780875075560567352115699122437 (-447460389252790131/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106801684076530230913910431315395025833473928114268442646571222074339360262085214672571229226621589578583936776295286334576651246728585950784039829320448228954793352251929146039769516104805637387998400485684766446784139032943451811926199095001349 (-55911128148922167/15625000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103787350848897625020189275736219885515361761768664563053570568901341578411168590579334779755180306234316333073306479723758617748338292381713256244654069468230044974420204952040579045158469027659748192844026897573007242647232256769152847168143616 (-893710103698436173/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104302975902464794522804806270955092949361081079373730996752759546467927639291150763465470360808395170886557172363503136141220774645419630173645453398419075834450507246017330764001676151806556808024363353279165704272578435176216624993512979431685 (-893858563327527791/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3058181830792255396220482631054888068167946626383806355675508030716138695464624711191098717446033155652539777403380181916365038297885919477507391180183016555741725475535815926219054239673853603047637901863167430854218706124443114760932837680525443 (-440289175231171848137/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079680785623497455606674893146647432164819951416345824238146003950114035442701249066830079100731239631981204497983922994818929045019783705447555283119857618190517653073523984020407151187754865700052815615177656952031687787241072106402577610965253 (-177353760919895943/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082297486396706360802447478874176927390888023126366687403026867769054670859184708880420328551370437929337130302601816984889527370828728241898744856321236751792607071308021665995090499374616047331137114365204669793976444735792052196049521227071750 (-177504456361068477/50000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104339467653326064780246093080792366571318932326211131205452527054257023474042433713726113742283130800490571524758592753124193945948141728862079562931928774907889945113649863296417468679288912057263416752809812957735849202171826545048686865416454 (-27933408836100171/7812500000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106496908932470682941922642041607239756259271195583930917226523987583604539766081113749999090810133784943738679039577725659654070691093095217316591839927213288774782042198151890929155676886980280151328839706040891568443742456925989401714788139270 (-894490312162928721/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730201836244388394180803663433499757088972781755498900274620350620800499926872409516897176694652202914233443666834065084951820161049917583904071929118045355687662921115915874900009044034294787977248677116261800231221085602054 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106787957343693525532310174026785101634785758855717514372754133705529703226719476588565108883852067707004342409203401848202040858331455938824208301912676830231769603376751357133916557133389573827560956385228776300619102025534007554751310678343943 (-279554408374353267/78125000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648705429184883538696648800174285974157363044771177330741674043747295868451994370946332777051644155915922407467708393856931557292347584934323922531795485948219758883205027503810905038014565755064822701570753340455405179306112 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103739867292994319933670123552515464804258688416368288154370183463327695080999633916605174111275358566274033546105973388615573768015912105458641668179951487798792402756302530999585655525420762188266880369446020547473581673383337419076125871571207 (-17873928795599871/5000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195305921855560778869151535318967333897674667473626205735819351430399209288533009847249506287955711955789832910771739548345880132422196345059663769875359107088795546009141311105616948226846569014911947118975446126051736944903 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p468_cap_checked : ∀ j,ClippedCapPowers.Valid (p468_model.capPower j) (p468_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p468_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤79) (j : Fin n) :
    Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p468_supportThrough32 : ∀ j : Fin 32,((p468_model.core.support (p468_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p468_model.core.support (p468_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p468_supportThrough64 : ∀ j : Fin 32,((p468_model.core.support (p468_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p468_model.core.support (p468_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p468_supportThrough79 : ∀ j : Fin 15,((p468_model.core.support (p468_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 15,((p468_model.core.support (p468_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p468_support_checked : ∀ j,((p468_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p468_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p468_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p468_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p468_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h79 : j.val<79
  · let offset : Fin 15 := ⟨j.val-64,by omega⟩
    have atIndex : p468_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p468_supportThrough79 offset
    rwa [atIndex] at valid
  omega

private def p468_packedTree0 : ScopedClippedTree 79 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105887983770706053595696272538218035049666628471977377910030095359338653042112292840516276852200499870525483904897919249772604507339590584869909292026110198436121902118332019690318790503525981895256261559226603910756558498840851637280803168899203 (-223578739108007727/62500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106539209149029366866173914734650235719182659330102637997106193533590977482064302334618793656765725650847774408861031412407388993421245004991692043803694012178356478127927579604620955258564315386235053221487861676365248004677969000949226573947009 (-447251238601410423/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106652695629045406790166390898667489065734832857311960303251873194013858114973924292517914735989969938668522746958323789747176151029190850223246929535373221807627960788445621213805454922757454431526809779703764450795700784523100787524163204784259 (-447267577609648239/125000000000000000:ℚ) true)))

private theorem p468_packedTree0OK : p468_packedTree0.check p468_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p468_packedTree1 : ScopedClippedTree 79 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107991924652799230873694333481761997759466801088294801392505845107755979106696053355647808885806284682151150780030922493571901634391018116096238035830899652841884749560708301847459340127051264798687219755702480082839780875075560567352115699122437 (-447460389252790131/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106801684076530230913910431315395025833473928114268442646571222074339360262085214672571229226621589578583936776295286334576651246728585950784039829320448228954793352251929146039769516104805637387998400485684766446784139032943451811926199095001349 (-55911128148922167/15625000000000000:ℚ) true))

private theorem p468_packedTree1OK : p468_packedTree1.check p468_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p468_packedTree2 : ScopedClippedTree 79 9 :=
  .split 0 true p468_packedTree0 p468_packedTree1

private theorem p468_packedTree2OK : p468_packedTree2.check p468_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree0OK,p468_packedTree1OK⟩

private def p468_packedTree3 : ScopedClippedTree 79 9 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103787350848897625020189275736219885515361761768664563053570568901341578411168590579334779755180306234316333073306479723758617748338292381713256244654069468230044974420204952040579045158469027659748192844026897573007242647232256769152847168143616 (-893710103698436173/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104302975902464794522804806270955092949361081079373730996752759546467927639291150763465470360808395170886557172363503136141220774645419630173645453398419075834450507246017330764001676151806556808024363353279165704272578435176216624993512979431685 (-893858563327527791/250000000000000000:ℚ) true))

private theorem p468_packedTree3OK : p468_packedTree3.check p468_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p468_packedTree4 : ScopedClippedTree 79 9 :=
  .split 2 true p468_packedTree2 p468_packedTree3

private theorem p468_packedTree4OK : p468_packedTree4.check p468_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree2OK,p468_packedTree3OK⟩

private def p468_packedTree5 : ScopedClippedTree 79 9 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3058181830792255396220482631054888068167946626383806355675508030716138695464624711191098717446033155652539777403380181916365038297885919477507391180183016555741725475535815926219054239673853603047637901863167430854218706124443114760932837680525443 (-440289175231171848137/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079680785623497455606674893146647432164819951416345824238146003950114035442701249066830079100731239631981204497983922994818929045019783705447555283119857618190517653073523984020407151187754865700052815615177656952031687787241072106402577610965253 (-177353760919895943/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3082297486396706360802447478874176927390888023126366687403026867769054670859184708880420328551370437929337130302601816984889527370828728241898744856321236751792607071308021665995090499374616047331137114365204669793976444735792052196049521227071750 (-177504456361068477/50000000000000000:ℚ) true))

private theorem p468_packedTree5OK : p468_packedTree5.check p468_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p468_packedTree6 : ScopedClippedTree 79 9 :=
  .split 1 true p468_packedTree4 p468_packedTree5

private theorem p468_packedTree6OK : p468_packedTree6.check p468_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree4OK,p468_packedTree5OK⟩

private def p468_packedTree7 : ScopedClippedTree 79 9 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104339467653326064780246093080792366571318932326211131205452527054257023474042433713726113742283130800490571524758592753124193945948141728862079562931928774907889945113649863296417468679288912057263416752809812957735849202171826545048686865416454 (-27933408836100171/7812500000000000:ℚ) true)

private theorem p468_packedTree7OK : p468_packedTree7.check p468_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p468_packedTree8 : ScopedClippedTree 79 9 :=
  .split 1 false p468_packedTree6 p468_packedTree7

private theorem p468_packedTree8OK : p468_packedTree8.check p468_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree6OK,p468_packedTree7OK⟩

private def p468_packedTree9 : ScopedClippedTree 79 9 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106496908932470682941922642041607239756259271195583930917226523987583604539766081113749999090810133784943738679039577725659654070691093095217316591839927213288774782042198151890929155676886980280151328839706040891568443742456925989401714788139270 (-894490312162928721/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730201836244388394180803663433499757088972781755498900274620350620800499926872409516897176694652202914233443666834065084951820161049917583904071929118045355687662921115915874900009044034294787977248677116261800231221085602054 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p468_packedTree9OK : p468_packedTree9.check p468_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p468_packedTree10 : ScopedClippedTree 79 9 :=
  .split 2 false p468_packedTree8 p468_packedTree9

private theorem p468_packedTree10OK : p468_packedTree10.check p468_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree8OK,p468_packedTree9OK⟩

private def p468_packedTree11 : ScopedClippedTree 79 9 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106787957343693525532310174026785101634785758855717514372754133705529703226719476588565108883852067707004342409203401848202040858331455938824208301912676830231769603376751357133916557133389573827560956385228776300619102025534007554751310678343943 (-279554408374353267/78125000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648705429184883538696648800174285974157363044771177330741674043747295868451994370946332777051644155915922407467708393856931557292347584934323922531795485948219758883205027503810905038014565755064822701570753340455405179306112 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103739867292994319933670123552515464804258688416368288154370183463327695080999633916605174111275358566274033546105973388615573768015912105458641668179951487798792402756302530999585655525420762188266880369446020547473581673383337419076125871571207 (-17873928795599871/5000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195305921855560778869151535318967333897674667473626205735819351430399209288533009847249506287955711955789832910771739548345880132422196345059663769875359107088795546009141311105616948226846569014911947118975446126051736944903 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p468_packedTree11OK : p468_packedTree11.check p468_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p468_packedTree12 : ScopedClippedTree 79 9 :=
  .split 0 false p468_packedTree10 p468_packedTree11

private theorem p468_packedTree12OK : p468_packedTree12.check p468_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p468_packedTree10OK,p468_packedTree11OK⟩

private theorem p468_tree_checked : p468_tree.check p468_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p468_tree=p468_packedTree12 from rfl]
  exact p468_packedTree12OK

private theorem p468_numeric300PositiveNoncyclic301d100To151d50Off02MinTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p468_model.core.parameters p X p468_model.core.orders p468_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p468_model.core.signs i (p468_model.core.orders i 0))
    (bank : p468_tree.BanksSound p468_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p468_model.core.orders p468_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p468_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p468_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p468_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p468_cap_checked,fun j => Fin.elim0 j⟩ ranges p468_tree bank p468_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off02MinTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p468_model.core.parameters.k:ℝ) (p468_model.core.parameters.A:ℝ)
      (p468_model.core.parameters.d:ℝ) (pairOrbitRow P) p468_model.core.orders p468_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p468_model.core.orders p468_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p468_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p468_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p468_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p468_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p468_model.core.parameters.firstTail:ℝ)+(p468_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p468_model.core.signs i (p468_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p468_numeric300PositiveNoncyclic301d100To151d50Off02MinTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 0 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 0 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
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

theorem exclude300PositiveNoncyclic301d100To151d50Off02MinCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off02MinTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p472_supportWords : Array ℕ := #[983210974260331055047929545623061871295417842751467817211691828319347754564331597378623358990218134029372280631297205526011313076740600771418633247385689393771861388160668618605519013658822415086011861974155311202577045410563501676990009793464996282932143693265451628733349985571147742681483768443570242955467348292860894372355543351079255273183895805692871798382429871612238612965706071110763694837435227239955456,
  446306404758181566901155179572866188208591100020621358049164371872628303539333314298083656616973645347316319193099475184026943732422071014312430550756390476287345186491897034172002119046819563969857047849797492940656197012179959816101307250001468228232062484856827193719622978677075724919467490515123872072669132558175693251827959863712851455142123742120788844716830871488092711312479440674490635165422787890686991,
  840596800555049684752592873858758462691738284679050226484637797427391129752408633325045640793413797989724897418196586018175769417221816987591774857261437903584107004887091471345830439927421653297420433605246543073783256200687408260867568693203437915446997757158542268054292334975111571639341621139517306430918840740901309906250861035223159365427282171966584523730938930436083660046304746607367632630135888185059278,
  830510678251059943664477651762913684081962104081547300169728506374842618156341962264889915970962210081588156465646927687880116719359307575545795774016328567085820784050881743170787421354677705218316292719790287530769348634644654818419905438918152061322639994518736364123867972105911387614527000057619205786106792920116536504235628764407497709169309161972758909751541626764677162600105702167100642456934586726411314,
  176939449122741456299900274611935709648144344436457709079039723470355608324354286448227852524003408822843560675358357182711040115200486106704269798065761116589718745341262326500239839988055006394956649369311440988998362099192774586107901915003142104927887151223495025379708026602089621]

private def p472_model : ClippedChartReplay 64 75 8 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p472_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980940340167/5000000000000:ℚ),(44526889039/1250000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p472_tree : ScopedClippedTree 75 8 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105835290828527130438590987301758943843831464980631307212396880095629526170641743648292180768336376325045848712796569128587070395999596683360403172744310947441695501545083577912563948546308026531355272471690030084017986816079509526934797490848000 (-894299780036892217063/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105520487615887261133850188724116521482772133412878409335615540149045834702941209624527840137577278742485878730145733310936495692676260288238030301549012963033196267911988822160624298926219261212520340322186564979844838819736440307624618389983362 (-357683664328326183003/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106701273156065836281098894225016253500928609360240220268587547121249763387327956899821268824598088662260633861043246427810241556945288743476845969338222163856220028922628761838455173614844952055467159914798941976826354085563535068452206903558403 (-894549170574524683/250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103461998629049466737167114620802312275910775013331574912870292097723849917423598639963952175868649102219163282648134418249314243896046532058356068200269315986108763944262919551426801172997672953360390963092496438898441897695335689382114150948994 (-893616415908403613/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105214514312984555406050439411077556136540458132628172319613447248950097251791596791368216591409556670575643287618226050150743742864761807904623345321705162900266726118368505010199781700787373659868795207744319805151989007049371619667643804520578 (-447060532319902713/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087048368539338902698780167927892105995139854383642256250510096649089001161503799779002208339303444449246250261335080556878345239037796438272610357957671478366009952988951536387168547242781489967758495812641467456529915178700927653954663051694336 (-35555610614375711/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084020595095115864765346357123065478966635739179449315092378084296364662777823710775779887161033289575362561106402585085340601080110185817298380541370684734446246173946897001722178553810229354379363249996112620969081947171000709621806492028244098 (-444009216115669619/125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105307788374250708450455787363350821450311266371701446754011777266667397962455971574091684352235340057637329419667851025667121823209252178825701557547577758451589911980109672039849711847334709386718578505176326620173510419834177728843170976170114 (-223536975094263276907/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100401874896053973065590240310073759946766901318502181897908103136461585679403060880940735549993736921413795055742129808311703643874047044318337899309890654097965290370204787177950079330126873327471206923165618764408396098770706963838391585034370 (-178547055986039447/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088019085577950548391513881503910732430613522798709491271913166956571701352047539476443845243534343407902100989760190986320160224562207537389401236789216406323328921997988129818277505377338341565617460235815065599295132248421868268066829983809798 (-4445848760154421/1250000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107845098100618622736819415002105065061247320233731768682678890041044080060624700815843959464877635781094736046368346732234175933736417319570752836244409813023309311562550218545023297766707510154400497170670538518498132571653232230030914089910534 (-111859811223005281/31250000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3030962709360994324146273511921885073362162818043457840630803356314831497296547105553632535423526284769396958695334138967820033918102995185858879302715263748944965016350196725529096180259902661004645741207889044986150243044059054560476308136001798 (-2181852120743517/625000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730215956314181935266720766318300430300379631424212622114484996066641368518529948904752247711822489606786492982490622451068490093592796175948748154174277019481670506882487674241031583624724319469542928055133726421320977088774 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106686712921425778660401774887313471492399443713128187591868082966834100154761073162820760552363873544851877658469456622032714152402106585042968095814058021379331918704185982716423090891386659762767603813751683108192644926066015631828869599723783 (-447272475358696419/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648708253198842246907248121581722640285917227787518183179066913265885953878874033876789198570431887319939124566411650511432762139266692378628840186200513239461705168784964330922918279748062357233712318605628829765234922553472 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982460147481448673000771162073816670751815498579007434661368264315612842640102379627510246945988972548670613145528493827988488206989566424010524231602464258446127351764171772116690120504848552335102407958555969897127308427527 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195300273827643362432903522973754644699620039085126432371645103376924506254095753539465746999428019666689221410491110749877254394426695333657646386500545137275383541415801450118169132294803522255887869474049219054680373461255 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p472_cap_checked : ∀ j,ClippedCapPowers.Valid (p472_model.capPower j) (p472_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p472_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤75) (j : Fin n) :
    Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p472_supportThrough32 : ∀ j : Fin 32,((p472_model.core.support (p472_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p472_model.core.support (p472_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p472_supportThrough64 : ∀ j : Fin 32,((p472_model.core.support (p472_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p472_model.core.support (p472_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p472_supportThrough75 : ∀ j : Fin 11,((p472_model.core.support (p472_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 11,((p472_model.core.support (p472_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p472_support_checked : ∀ j,((p472_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p472_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p472_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p472_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p472_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h75 : j.val<75
  · let offset : Fin 11 := ⟨j.val-64,by omega⟩
    have atIndex : p472_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p472_supportThrough75 offset
    rwa [atIndex] at valid
  omega

private def p472_packedTree0 : ScopedClippedTree 75 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105835290828527130438590987301758943843831464980631307212396880095629526170641743648292180768336376325045848712796569128587070395999596683360403172744310947441695501545083577912563948546308026531355272471690030084017986816079509526934797490848000 (-894299780036892217063/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105520487615887261133850188724116521482772133412878409335615540149045834702941209624527840137577278742485878730145733310936495692676260288238030301549012963033196267911988822160624298926219261212520340322186564979844838819736440307624618389983362 (-357683664328326183003/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106701273156065836281098894225016253500928609360240220268587547121249763387327956899821268824598088662260633861043246427810241556945288743476845969338222163856220028922628761838455173614844952055467159914798941976826354085563535068452206903558403 (-894549170574524683/250000000000000000:ℚ) true)))

private theorem p472_packedTree0OK : p472_packedTree0.check p472_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p472_packedTree1 : ScopedClippedTree 75 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103461998629049466737167114620802312275910775013331574912870292097723849917423598639963952175868649102219163282648134418249314243896046532058356068200269315986108763944262919551426801172997672953360390963092496438898441897695335689382114150948994 (-893616415908403613/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105214514312984555406050439411077556136540458132628172319613447248950097251791596791368216591409556670575643287618226050150743742864761807904623345321705162900266726118368505010199781700787373659868795207744319805151989007049371619667643804520578 (-447060532319902713/125000000000000000:ℚ) true))

private theorem p472_packedTree1OK : p472_packedTree1.check p472_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p472_packedTree2 : ScopedClippedTree 75 8 :=
  .split 0 true p472_packedTree0 p472_packedTree1

private theorem p472_packedTree2OK : p472_packedTree2.check p472_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree0OK,p472_packedTree1OK⟩

private def p472_packedTree3 : ScopedClippedTree 75 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087048368539338902698780167927892105995139854383642256250510096649089001161503799779002208339303444449246250261335080556878345239037796438272610357957671478366009952988951536387168547242781489967758495812641467456529915178700927653954663051694336 (-35555610614375711/10000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3084020595095115864765346357123065478966635739179449315092378084296364662777823710775779887161033289575362561106402585085340601080110185817298380541370684734446246173946897001722178553810229354379363249996112620969081947171000709621806492028244098 (-444009216115669619/125000000000000000:ℚ) true))

private theorem p472_packedTree3OK : p472_packedTree3.check p472_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p472_packedTree4 : ScopedClippedTree 75 8 :=
  .split 2 true p472_packedTree2 p472_packedTree3

private theorem p472_packedTree4OK : p472_packedTree4.check p472_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree2OK,p472_packedTree3OK⟩

private def p472_packedTree5 : ScopedClippedTree 75 8 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105307788374250708450455787363350821450311266371701446754011777266667397962455971574091684352235340057637329419667851025667121823209252178825701557547577758451589911980109672039849711847334709386718578505176326620173510419834177728843170976170114 (-223536975094263276907/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100401874896053973065590240310073759946766901318502181897908103136461585679403060880940735549993736921413795055742129808311703643874047044318337899309890654097965290370204787177950079330126873327471206923165618764408396098770706963838391585034370 (-178547055986039447/50000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088019085577950548391513881503910732430613522798709491271913166956571701352047539476443845243534343407902100989760190986320160224562207537389401236789216406323328921997988129818277505377338341565617460235815065599295132248421868268066829983809798 (-4445848760154421/1250000000000000:ℚ) true))

private theorem p472_packedTree5OK : p472_packedTree5.check p472_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p472_packedTree6 : ScopedClippedTree 75 8 :=
  .split 1 true p472_packedTree4 p472_packedTree5

private theorem p472_packedTree6OK : p472_packedTree6.check p472_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree4OK,p472_packedTree5OK⟩

private def p472_packedTree7 : ScopedClippedTree 75 8 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107845098100618622736819415002105065061247320233731768682678890041044080060624700815843959464877635781094736046368346732234175933736417319570752836244409813023309311562550218545023297766707510154400497170670538518498132571653232230030914089910534 (-111859811223005281/31250000000000000:ℚ) true)

private theorem p472_packedTree7OK : p472_packedTree7.check p472_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p472_packedTree8 : ScopedClippedTree 75 8 :=
  .split 1 false p472_packedTree6 p472_packedTree7

private theorem p472_packedTree8OK : p472_packedTree8.check p472_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree6OK,p472_packedTree7OK⟩

private def p472_packedTree9 : ScopedClippedTree 75 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3030962709360994324146273511921885073362162818043457840630803356314831497296547105553632535423526284769396958695334138967820033918102995185858879302715263748944965016350196725529096180259902661004645741207889044986150243044059054560476308136001798 (-2181852120743517/625000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730215956314181935266720766318300430300379631424212622114484996066641368518529948904752247711822489606786492982490622451068490093592796175948748154174277019481670506882487674241031583624724319469542928055133726421320977088774 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p472_packedTree9OK : p472_packedTree9.check p472_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p472_packedTree10 : ScopedClippedTree 75 8 :=
  .split 2 false p472_packedTree8 p472_packedTree9

private theorem p472_packedTree10OK : p472_packedTree10.check p472_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree8OK,p472_packedTree9OK⟩

private def p472_packedTree11 : ScopedClippedTree 75 8 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106686712921425778660401774887313471492399443713128187591868082966834100154761073162820760552363873544851877658469456622032714152402106585042968095814058021379331918704185982716423090891386659762767603813751683108192644926066015631828869599723783 (-447272475358696419/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648708253198842246907248121581722640285917227787518183179066913265885953878874033876789198570431887319939124566411650511432762139266692378628840186200513239461705168784964330922918279748062357233712318605628829765234922553472 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982460147481448673000771162073816670751815498579007434661368264315612842640102379627510246945988972548670613145528493827988488206989566424010524231602464258446127351764171772116690120504848552335102407958555969897127308427527 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195300273827643362432903522973754644699620039085126432371645103376924506254095753539465746999428019666689221410491110749877254394426695333657646386500545137275383541415801450118169132294803522255887869474049219054680373461255 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p472_packedTree11OK : p472_packedTree11.check p472_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p472_packedTree12 : ScopedClippedTree 75 8 :=
  .split 0 false p472_packedTree10 p472_packedTree11

private theorem p472_packedTree12OK : p472_packedTree12.check p472_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p472_packedTree10OK,p472_packedTree11OK⟩

private theorem p472_tree_checked : p472_tree.check p472_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p472_tree=p472_packedTree12 from rfl]
  exact p472_packedTree12OK

private theorem p472_numeric300PositiveNoncyclic301d100To151d50Off10MinTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p472_model.core.parameters p X p472_model.core.orders p472_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p472_model.core.signs i (p472_model.core.orders i 0))
    (bank : p472_tree.BanksSound p472_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p472_model.core.orders p472_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p472_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p472_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p472_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p472_cap_checked,fun j => Fin.elim0 j⟩ ranges p472_tree bank p472_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off10MinTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p472_model.core.parameters.k:ℝ) (p472_model.core.parameters.A:ℝ)
      (p472_model.core.parameters.d:ℝ) (pairOrbitRow P) p472_model.core.orders p472_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p472_model.core.orders p472_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p472_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p472_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p472_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p472_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p472_model.core.parameters.firstTail:ℝ)+(p472_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p472_model.core.signs i (p472_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p472_numeric300PositiveNoncyclic301d100To151d50Off10MinTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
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

theorem exclude300PositiveNoncyclic301d100To151d50Off10MinCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off10MinTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p476_supportWords : Array ℕ := #[441199153464753954424059364172533532420381675915290047455189489783362020855147224580314143274832688526106583443979688525776567703370485773671242280082332507596016477671705074281502698741920749313021171284382256939483201354386847192415229860765477168896515972763622876530071445120549435992561319164716221481650385356251108626232836070758680799569136453619801628791525778161156498331009235021953446230818676782228395,
  417825352076507892274022171265349230785424115738089176728924662247490330251094620755876169774822857302165006808398945866932734197616493436320366985338522584608658034627684907752290190374178421548633646253716990210359774111108889060091192473231870621817231901842980903836554377081279581023524840855159906034074186884117117614913419970981206866645475258004074817946708173590841247142107415219827040280470856193513703,
  848859542147756532146842744679209686315459746361957833297221892503939671601018446977489326184872665000206434886175660397641891893750567086113743785404924599931999639960413834253193967457827453789400414318266956231793133647285268455982311685628848121839251372970263019790597821636931054131906667577754270471555576448143830718205733246989206197006709777722096588360754099960991867057731854087941471218771595747437139,
  996259525556802718820103849940738908802511389120315411650140799892896126332214466283704618000230303318725230783673186957954165674518234330800099253554242231263049884194337678648698168026022684917695493747094105815675887932089197046607777152103899331543073729897260118887900591375483771006901992768808134398071107459410739239990176064506005785948732627028892682237047740610655578639425015824610930656947195013317437,
  824796687717668307982727678878125866805334218855807848123836078752201360915316578682284849323084732192672997503367046330361280946]

private def p476_model : ClippedChartReplay 64 69 7 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p476_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p476_tree : ScopedClippedTree 69 7 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107019775032961322935130296540180888163541166792754433755619491264909568930089377803258714382684597186126990871095850107760094143062101786606282497552956179032251625835930856642751174970555679218157215868008163571344806238148683178075500957917440 (-111830105533243431231/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3099485674084817633030681721743912570634954998833297810576028272451052426082410169259888739480484347521839813557404823860390254665319771355211603881320198111996024437649332382930649299781902055382999076695612704478227060274952319914534978410512641 (-446235735439024059/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073764068879297027201164052595423742557502044507092618446793154446180853230640792114856786398149436698494784046866064358711225223580689176800408724372480471791994196846466202866576056168822040111078871854653647558065612632063006106118023434461312 (-885065134468392987/250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076225269472176854459048648602024871121572451759877387118391992387744095833905096746950844898772255429061840738106058675628083372831497791281913724977069545565864541781040340873413112923888836367519765898469462261340001401973742787635404004810882 (-442886907377771469/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3070192018756989469225661311159970964573250935015186419062775570641446956941986934521206662436422045469309777692816603786216583709092294630961437085518069610141387312214509636188370969518992382042582166823351405039794762748586989477707726952288386 (-176807321473803639/50000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069332652350021140938669249479308630357546830973452902918606390385763540525942721625645212241730214142684721911994442330088103902103576716924560253461646287162645907733322623747960005617236397333394697443446222328494365297637839701347482667000066 (-1767578313074284352187/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3002414256739903513873662791029631195576597151705828463231052122891491378179347919428918491472682504946967800587625167573945856906224268016340298788985170151311447929729615934742476877598692933382743350571699706618923524401843786824613720717639810 (-216130137223644621/62500000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089282439890599424063882324468383243435695652322636444378741844697425733318028966494511778675563428112866487749313207750256928581330400796398805248466341392854309258413460015836444202135935639057177396011274340004755628037827929863622660040163584 (-444766764031074651/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3062135103802217460036531534547335286903465828206897162175453046703163457833357645288767582615329022707903199023926295340134916180986692710850882851740699652113529946624717170210594495201397907193015973053345762678263089427251742411737024038006914 (-881716668455359401/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3044755653496994914473758821436648631920250146448515929019336615590325859043809635589889144700815713852905785864704738071650327583865427005405593965678320362035198305641899635048401041969772325897006404874996059266571127432961972435492941903827205 (-1753424850038313348009/500000000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081819394971255075053773615488449598083681861836996276069426971558900506447289827962803960966680446132502147362173008584604348071255313887888988879700160567272172501667944609060937161923699979732165006786577262355492135381372499141503809398673669 (-887384619205861133889/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3091360776639147150400879459455739661022074335014370331454702381639512679815939853560044725698815804967915334540774259388974210823913132398428065791904810537486234068710761778068982486223196809343208576600837337988136176821151799844585922668527877 (-222532994326240677/62500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730189128181574207194542707678540157514645293507070210949703355032902661570778618074748969894738190490867432410389627065652458462664355860002978148214951299537782339892027189838504505939038180061867086933441943909797953798405 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3019988381810248653162979683843631999970860513438226283596771160352043969562084901520265171913624886817257572550280610601089403352719388652435180848268399029789824183417163311501108110073660853988195050270087347067971980534899603614482972215795840 (-1739161766809842664659/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648742141366346745507805654931366997575547062324497742764176180947319847927491329009795766819541340131054906289009516825330863461936331055409326927046518391564799014400933489473656606518150838718427554204767420108155165016192 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982451675439572548361448513086336994174149094329990867601249333224008111155688318153660100071580135816470929879407128218110590600894909397325428054133007513367866548269807930058021786521129697458088866222940217656555900764422 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195291801785767237778531504455935610902538096502376772325383731297047110588371236299490111625174223002142749702243025813417178178185135673000412468976711269136317248964097384196609744747922811474351165495916393475392121340166 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p476_cap_checked : ∀ j,ClippedCapPowers.Valid (p476_model.capPower j) (p476_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p476_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤69) (j : Fin n) :
    Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p476_supportThrough32 : ∀ j : Fin 32,((p476_model.core.support (p476_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p476_model.core.support (p476_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p476_supportThrough64 : ∀ j : Fin 32,((p476_model.core.support (p476_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p476_model.core.support (p476_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p476_supportThrough69 : ∀ j : Fin 5,((p476_model.core.support (p476_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 5,((p476_model.core.support (p476_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p476_support_checked : ∀ j,((p476_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p476_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p476_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p476_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p476_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h69 : j.val<69
  · let offset : Fin 5 := ⟨j.val-64,by omega⟩
    have atIndex : p476_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p476_supportThrough69 offset
    rwa [atIndex] at valid
  omega

private def p476_packedTree0 : ScopedClippedTree 69 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107019775032961322935130296540180888163541166792754433755619491264909568930089377803258714382684597186126990871095850107760094143062101786606282497552956179032251625835930856642751174970555679218157215868008163571344806238148683178075500957917440 (-111830105533243431231/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3099485674084817633030681721743912570634954998833297810576028272451052426082410169259888739480484347521839813557404823860390254665319771355211603881320198111996024437649332382930649299781902055382999076695612704478227060274952319914534978410512641 (-446235735439024059/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3073764068879297027201164052595423742557502044507092618446793154446180853230640792114856786398149436698494784046866064358711225223580689176800408724372480471791994196846466202866576056168822040111078871854653647558065612632063006106118023434461312 (-885065134468392987/250000000000000000:ℚ) true)))

private theorem p476_packedTree0OK : p476_packedTree0.check p476_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p476_packedTree1 : ScopedClippedTree 69 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3076225269472176854459048648602024871121572451759877387118391992387744095833905096746950844898772255429061840738106058675628083372831497791281913724977069545565864541781040340873413112923888836367519765898469462261340001401973742787635404004810882 (-442886907377771469/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3070192018756989469225661311159970964573250935015186419062775570641446956941986934521206662436422045469309777692816603786216583709092294630961437085518069610141387312214509636188370969518992382042582166823351405039794762748586989477707726952288386 (-176807321473803639/50000000000000000:ℚ) true))

private theorem p476_packedTree1OK : p476_packedTree1.check p476_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p476_packedTree2 : ScopedClippedTree 69 7 :=
  .split 0 true p476_packedTree0 p476_packedTree1

private theorem p476_packedTree2OK : p476_packedTree2.check p476_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree0OK,p476_packedTree1OK⟩

private def p476_packedTree3 : ScopedClippedTree 69 7 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3069332652350021140938669249479308630357546830973452902918606390385763540525942721625645212241730214142684721911994442330088103902103576716924560253461646287162645907733322623747960005617236397333394697443446222328494365297637839701347482667000066 (-1767578313074284352187/500000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3002414256739903513873662791029631195576597151705828463231052122891491378179347919428918491472682504946967800587625167573945856906224268016340298788985170151311447929729615934742476877598692933382743350571699706618923524401843786824613720717639810 (-216130137223644621/62500000000000000:ℚ) true))

private theorem p476_packedTree3OK : p476_packedTree3.check p476_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p476_packedTree4 : ScopedClippedTree 69 7 :=
  .split 2 true p476_packedTree2 p476_packedTree3

private theorem p476_packedTree4OK : p476_packedTree4.check p476_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree2OK,p476_packedTree3OK⟩

private def p476_packedTree5 : ScopedClippedTree 69 7 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089282439890599424063882324468383243435695652322636444378741844697425733318028966494511778675563428112866487749313207750256928581330400796398805248466341392854309258413460015836444202135935639057177396011274340004755628037827929863622660040163584 (-444766764031074651/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3062135103802217460036531534547335286903465828206897162175453046703163457833357645288767582615329022707903199023926295340134916180986692710850882851740699652113529946624717170210594495201397907193015973053345762678263089427251742411737024038006914 (-881716668455359401/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3044755653496994914473758821436648631920250146448515929019336615590325859043809635589889144700815713852905785864704738071650327583865427005405593965678320362035198305641899635048401041969772325897006404874996059266571127432961972435492941903827205 (-1753424850038313348009/500000000000000000000:ℚ) true))

private theorem p476_packedTree5OK : p476_packedTree5.check p476_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p476_packedTree6 : ScopedClippedTree 69 7 :=
  .split 1 true p476_packedTree4 p476_packedTree5

private theorem p476_packedTree6OK : p476_packedTree6.check p476_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree4OK,p476_packedTree5OK⟩

private def p476_packedTree7 : ScopedClippedTree 69 7 :=
  .leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3081819394971255075053773615488449598083681861836996276069426971558900506447289827962803960966680446132502147362173008584604348071255313887888988879700160567272172501667944609060937161923699979732165006786577262355492135381372499141503809398673669 (-887384619205861133889/250000000000000000000:ℚ) true)

private theorem p476_packedTree7OK : p476_packedTree7.check p476_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p476_packedTree8 : ScopedClippedTree 69 7 :=
  .split 1 false p476_packedTree6 p476_packedTree7

private theorem p476_packedTree8OK : p476_packedTree8.check p476_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree6OK,p476_packedTree7OK⟩

private def p476_packedTree9 : ScopedClippedTree 69 7 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3091360776639147150400879459455739661022074335014370331454702381639512679815939853560044725698815804967915334540774259388974210823913132398428065791904810537486234068710761778068982486223196809343208576600837337988136176821151799844585922668527877 (-222532994326240677/62500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730189128181574207194542707678540157514645293507070210949703355032902661570778618074748969894738190490867432410389627065652458462664355860002978148214951299537782339892027189838504505939038180061867086933441943909797953798405 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p476_packedTree9OK : p476_packedTree9.check p476_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p476_packedTree10 : ScopedClippedTree 69 7 :=
  .split 2 false p476_packedTree8 p476_packedTree9

private theorem p476_packedTree10OK : p476_packedTree10.check p476_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree8OK,p476_packedTree9OK⟩

private def p476_packedTree11 : ScopedClippedTree 69 7 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3019988381810248653162979683843631999970860513438226283596771160352043969562084901520265171913624886817257572550280610601089403352719388652435180848268399029789824183417163311501108110073660853988195050270087347067971980534899603614482972215795840 (-1739161766809842664659/500000000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648742141366346745507805654931366997575547062324497742764176180947319847927491329009795766819541340131054906289009516825330863461936331055409326927046518391564799014400933489473656606518150838718427554204767420108155165016192 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982451675439572548361448513086336994174149094329990867601249333224008111155688318153660100071580135816470929879407128218110590600894909397325428054133007513367866548269807930058021786521129697458088866222940217656555900764422 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195291801785767237778531504455935610902538096502376772325383731297047110588371236299490111625174223002142749702243025813417178178185135673000412468976711269136317248964097384196609744747922811474351165495916393475392121340166 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p476_packedTree11OK : p476_packedTree11.check p476_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p476_packedTree12 : ScopedClippedTree 69 7 :=
  .split 0 false p476_packedTree10 p476_packedTree11

private theorem p476_packedTree12OK : p476_packedTree12.check p476_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p476_packedTree10OK,p476_packedTree11OK⟩

private theorem p476_tree_checked : p476_tree.check p476_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p476_tree=p476_packedTree12 from rfl]
  exact p476_packedTree12OK

private theorem p476_numeric300PositiveNoncyclic301d100To151d50Diag1MinTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p476_model.core.parameters p X p476_model.core.orders p476_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p476_model.core.signs i (p476_model.core.orders i 0))
    (bank : p476_tree.BanksSound p476_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p476_model.core.orders p476_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p476_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p476_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p476_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p476_cap_checked,fun j => Fin.elim0 j⟩ ranges p476_tree bank p476_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Diag1MinTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p476_model.core.parameters.k:ℝ) (p476_model.core.parameters.A:ℝ)
      (p476_model.core.parameters.d:ℝ) (pairOrbitRow P) p476_model.core.orders p476_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p476_model.core.orders p476_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p476_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p476_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p476_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p476_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p476_model.core.parameters.firstTail:ℝ)+(p476_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p476_model.core.signs i (p476_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p476_numeric300PositiveNoncyclic301d100To151d50Diag1MinTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(41/50:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(1422331/10000000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (4266993/5000000:ℚ) 1 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (4266993/5000000:ℚ) 1 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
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

theorem exclude300PositiveNoncyclic301d100To151d50Diag1MinCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Diag1MinTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p480_supportWords : Array ℕ := #[857832421959944034408132343401287665314902978050238288270106003001285075600443795008469847543679107803667087131355930915357738244444784013498854812430064710083660060498762610817582505929038480045961299417518486097478528435807915265489700340536680903780550817257318228582260385782425307569816674909434769519538536601157702189112952647659594392091003843988508631207591682038722141844159080663710275306131881120929847,
  1000703271191122402706109942511195906486297967147341907352923151317416155631019413070297638136123291943962596168478295307541487222417308784657321238948058050733452092343338670002063127729020256071734604492615899358226220997815620933356603388117489021154017486666738066361575528014828465535349040536010843587617330271794704099778539636888859516887269835046868976313713128936309807281319695011872754807697550069349708,
  961808283419661856926030225216151047936268277002645551880544289325001650279149569499521718167379558229044365841237920442589863756186289478585223255182898860848848843676320387237050684368287403781451174757793893235260154685040379177237299280738148777326718241672271821791495457671714073285876529418218408857973503791941426369672084998278942202555390136413012696597795736305071371673962217505014258322434407033889873,
  996259525556802718820103849940738908802511389120315411650140799892896126332214058236606355670847837182122409212801076141212663701366475130923377910042526966563057787994198858860835411602643438710606822017071540793772532657122707491948496680391038782545340779612351861257610628488338221798450932620670831899993757310201352474590408589132029410057324352088431667970825079849560684428562573154201691853414441198068695,
  10660247334031392947817166293416282558998370236490652954407015560887180696053326943447167502553080519625]

private def p480_model : ClippedChartReplay 64 68 8 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p480_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980940340167/5000000000000:ℚ),(44526889039/1250000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p480_tree : ScopedClippedTree 68 8 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105207559782306610463544892879456031172881866494830577987823011160394951448010568798858714817645571709255369082944690016725870693594014266886813459853468916652067749708866387469803510342146955744287230220461860482624742202962161898909451965755522 (-894119035767504139/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103145684694389580180801591105759405275637243705338761794076103215804004141326801689495381593293893269144346397680736381037525947755495194859573103389322328265390623325732188212498733019485632676095471820779329099560472485729303293651053667623042 (-893525351446542849/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103367448268146080577423686538207204012900078134705948965116115172405805356434160114301059879707495368828180095484223650097375833051493958073800503659878826888321948050640218420770166674652113715998074697660301627637796775161429781767701023731842 (-446794590656764587/125000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3054900646752650393388303725885816465018381307498024033597344931620634735454076254031183342986182428893710715132602079814198145761448537819855384273614504010294421886057804868271737917573903368404614375870532708399984910974045956140844846072963202 (-439816788609341743/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3054900646752650393388303725885816465018381307498024033597344931620634735454076254031183342986182428893710715132602079814198145761448537819855275684647112853460243055993660914341752668837403643961897157219771939419533536256916339087927761905361026 (-439816787148834031/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098970491829083528862823344029093854206096317638973319067269244996663359954414452325799171844934344841417855482620711083019329062136846770716561192646110355172686132250206835824203961592694666915038736576076983896380454249733758455842367134081154 (-892323120970720791/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3053711864804539076666687548313621334932413806723001398936998298234077645789023479888917642914493740272658279043126693039871362765296779725654049381187988690194014813083086470464147852805668805729026982114027865641098611032485535119454794610847874 (-175858254765567027/50000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107337104797944751757255236837807209826642447372225060990375971209554781267808718664878580092096663446709090806237955535829868761794491669737916901693634633877673533121576232916209508265654569410644203947506599582250890115860913610799771753574530 (-894732238780376107/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079604832771597937945470896953773149547772381972089917936449900847796879693512458542435046572531836919984037570313712414268176257018478112364710310796260874774726907721300863673482224742071676249027959501792526499399174835689476127996973498826882 (-886746939210152301/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100690084191756545557922192700506217863087661859096270309973003542261824406628881526715728542020332269162673009786107963209043108041419483015497195077379995100400473247204900212948167347739527750754959647402392933032172177218646428010320504029446 (-27900571439320341/7812500000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103414619260871760403471964101718057162467562028525942121754261244149580169123375773673188428808820626203675305055073196530890661121682182513868711099638468962425379601920645530788208660755296775165689043263960736801950484127153195020809151709446 (-446801390476133097/125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088817580306288175996526517077781194655434323162588494498390039322910560731033432318693337330354749031221950872747918530152383991805756435046365569095865728511611545970750819773120021332453236698749946187249178838850653135461292778844952388960518 (-8893996863134487/2500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730208896279285164719529579695492149376640690378929343956174564061488213713291454452650207538783041111073373330102375670494508325157849638846690191913893339057883872023585749196934308825251862467807644134613138612884522139910 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103958348953396921628944462828395289196151399079591021403127418976871138162338060549345807219097539961255698526955908761819336716243643583191964322029230548748923666733731245316211646828471849643038967763490722934321774640094823585813471078293632 (-111719918244320479/31250000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648687073094151935279469817116108874234849465348890298588865390608945432953622810272398753272834795625834486716026086223835166924470549954277008577936985105198529364371130805373000448045254241508374158251719099309175543890048 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982453087446551902470510516172640166055958837460239595157440084848841600450984307805149901471881268669820755285796318983849873360574916917520992683465560879747458406874002937741386577998558170267087259303652430499167591203079 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195290389778787883669469501369632438603024439405251828984340169283667279533564209982328935445869035510960765823422874105749291051188197643187424367036819719612260929982691607529041423807895020265352067612746932719245153272071 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p480_cap_checked : ∀ j,ClippedCapPowers.Valid (p480_model.capPower j) (p480_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p480_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤68) (j : Fin n) :
    Fin 68 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p480_supportThrough32 : ∀ j : Fin 32,((p480_model.core.support (p480_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p480_model.core.support (p480_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p480_supportThrough64 : ∀ j : Fin 32,((p480_model.core.support (p480_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p480_model.core.support (p480_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p480_supportThrough68 : ∀ j : Fin 4,((p480_model.core.support (p480_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 4,((p480_model.core.support (p480_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p480_support_checked : ∀ j,((p480_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p480_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p480_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p480_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p480_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h68 : j.val<68
  · let offset : Fin 4 := ⟨j.val-64,by omega⟩
    have atIndex : p480_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p480_supportThrough68 offset
    rwa [atIndex] at valid
  omega

private def p480_packedTree0 : ScopedClippedTree 68 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105207559782306610463544892879456031172881866494830577987823011160394951448010568798858714817645571709255369082944690016725870693594014266886813459853468916652067749708866387469803510342146955744287230220461860482624742202962161898909451965755522 (-894119035767504139/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103145684694389580180801591105759405275637243705338761794076103215804004141326801689495381593293893269144346397680736381037525947755495194859573103389322328265390623325732188212498733019485632676095471820779329099560472485729303293651053667623042 (-893525351446542849/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103367448268146080577423686538207204012900078134705948965116115172405805356434160114301059879707495368828180095484223650097375833051493958073800503659878826888321948050640218420770166674652113715998074697660301627637796775161429781767701023731842 (-446794590656764587/125000000000000000:ℚ) true)))

private theorem p480_packedTree0OK : p480_packedTree0.check p480_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p480_packedTree1 : ScopedClippedTree 68 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3054900646752650393388303725885816465018381307498024033597344931620634735454076254031183342986182428893710715132602079814198145761448537819855384273614504010294421886057804868271737917573903368404614375870532708399984910974045956140844846072963202 (-439816788609341743/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3054900646752650393388303725885816465018381307498024033597344931620634735454076254031183342986182428893710715132602079814198145761448537819855275684647112853460243055993660914341752668837403643961897157219771939419533536256916339087927761905361026 (-439816787148834031/125000000000000000:ℚ) true))

private theorem p480_packedTree1OK : p480_packedTree1.check p480_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p480_packedTree2 : ScopedClippedTree 68 8 :=
  .split 0 true p480_packedTree0 p480_packedTree1

private theorem p480_packedTree2OK : p480_packedTree2.check p480_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree0OK,p480_packedTree1OK⟩

private def p480_packedTree3 : ScopedClippedTree 68 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098970491829083528862823344029093854206096317638973319067269244996663359954414452325799171844934344841417855482620711083019329062136846770716561192646110355172686132250206835824203961592694666915038736576076983896380454249733758455842367134081154 (-892323120970720791/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3053711864804539076666687548313621334932413806723001398936998298234077645789023479888917642914493740272658279043126693039871362765296779725654049381187988690194014813083086470464147852805668805729026982114027865641098611032485535119454794610847874 (-175858254765567027/50000000000000000:ℚ) true))

private theorem p480_packedTree3OK : p480_packedTree3.check p480_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p480_packedTree4 : ScopedClippedTree 68 8 :=
  .split 2 true p480_packedTree2 p480_packedTree3

private theorem p480_packedTree4OK : p480_packedTree4.check p480_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree2OK,p480_packedTree3OK⟩

private def p480_packedTree5 : ScopedClippedTree 68 8 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107337104797944751757255236837807209826642447372225060990375971209554781267808718664878580092096663446709090806237955535829868761794491669737916901693634633877673533121576232916209508265654569410644203947506599582250890115860913610799771753574530 (-894732238780376107/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3079604832771597937945470896953773149547772381972089917936449900847796879693512458542435046572531836919984037570313712414268176257018478112364710310796260874774726907721300863673482224742071676249027959501792526499399174835689476127996973498826882 (-886746939210152301/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100690084191756545557922192700506217863087661859096270309973003542261824406628881526715728542020332269162673009786107963209043108041419483015497195077379995100400473247204900212948167347739527750754959647402392933032172177218646428010320504029446 (-27900571439320341/7812500000000000:ℚ) true))

private theorem p480_packedTree5OK : p480_packedTree5.check p480_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p480_packedTree6 : ScopedClippedTree 68 8 :=
  .split 1 true p480_packedTree4 p480_packedTree5

private theorem p480_packedTree6OK : p480_packedTree6.check p480_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree4OK,p480_packedTree5OK⟩

private def p480_packedTree7 : ScopedClippedTree 68 8 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103414619260871760403471964101718057162467562028525942121754261244149580169123375773673188428808820626203675305055073196530890661121682182513868711099638468962425379601920645530788208660755296775165689043263960736801950484127153195020809151709446 (-446801390476133097/125000000000000000:ℚ) true)

private theorem p480_packedTree7OK : p480_packedTree7.check p480_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p480_packedTree8 : ScopedClippedTree 68 8 :=
  .split 1 false p480_packedTree6 p480_packedTree7

private theorem p480_packedTree8OK : p480_packedTree8.check p480_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree6OK,p480_packedTree7OK⟩

private def p480_packedTree9 : ScopedClippedTree 68 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088817580306288175996526517077781194655434323162588494498390039322910560731033432318693337330354749031221950872747918530152383991805756435046365569095865728511611545970750819773120021332453236698749946187249178838850653135461292778844952388960518 (-8893996863134487/2500000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730208896279285164719529579695492149376640690378929343956174564061488213713291454452650207538783041111073373330102375670494508325157849638846690191913893339057883872023585749196934308825251862467807644134613138612884522139910 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p480_packedTree9OK : p480_packedTree9.check p480_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p480_packedTree10 : ScopedClippedTree 68 8 :=
  .split 2 false p480_packedTree8 p480_packedTree9

private theorem p480_packedTree10OK : p480_packedTree10.check p480_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree8OK,p480_packedTree9OK⟩

private def p480_packedTree11 : ScopedClippedTree 68 8 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(10619/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103958348953396921628944462828395289196151399079591021403127418976871138162338060549345807219097539961255698526955908761819336716243643583191964322029230548748923666733731245316211646828471849643038967763490722934321774640094823585813471078293632 (-111719918244320479/31250000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648687073094151935279469817116108874234849465348890298588865390608945432953622810272398753272834795625834486716026086223835166924470549954277008577936985105198529364371130805373000448045254241508374158251719099309175543890048 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982453087446551902470510516172640166055958837460239595157440084848841600450984307805149901471881268669820755285796318983849873360574916917520992683465560879747458406874002937741386577998558170267087259303652430499167591203079 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195290389778787883669469501369632438603024439405251828984340169283667279533564209982328935445869035510960765823422874105749291051188197643187424367036819719612260929982691607529041423807895020265352067612746932719245153272071 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p480_packedTree11OK : p480_packedTree11.check p480_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p480_packedTree12 : ScopedClippedTree 68 8 :=
  .split 0 false p480_packedTree10 p480_packedTree11

private theorem p480_packedTree12OK : p480_packedTree12.check p480_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p480_packedTree10OK,p480_packedTree11OK⟩

private theorem p480_tree_checked : p480_tree.check p480_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p480_tree=p480_packedTree12 from rfl]
  exact p480_packedTree12OK

private theorem p480_numeric300PositiveNoncyclic301d100To151d50Off12MinTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p480_model.core.parameters p X p480_model.core.orders p480_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p480_model.core.signs i (p480_model.core.orders i 0))
    (bank : p480_tree.BanksSound p480_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p480_model.core.orders p480_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p480_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p480_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p480_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p480_cap_checked,fun j => Fin.elim0 j⟩ ranges p480_tree bank p480_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off12MinTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p480_model.core.parameters.k:ℝ) (p480_model.core.parameters.A:ℝ)
      (p480_model.core.parameters.d:ℝ) (pairOrbitRow P) p480_model.core.orders p480_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p480_model.core.orders p480_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p480_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p480_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p480_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p480_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p480_model.core.parameters.firstTail:ℝ)+(p480_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p480_model.core.signs i (p480_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p480_numeric300PositiveNoncyclic301d100To151d50Off12MinTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
      · exact fun _ j => Fin.elim0 j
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
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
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

theorem exclude300PositiveNoncyclic301d100To151d50Off12MinCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off12MinTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p482_supportWords : Array ℕ := #[956727198226358281766273770324576960945484543243882121776944684694309159048588373457038115357992438575519859156679968173434352803693576339754928303102708260117131107147297436496455085382830495300054561283642208515886676391124126444611417082531817859246244215844070057467044747809037413212640312581087826171091808011707219432915701539890222392695186763423323019446687257514924416346439110671390227576790361509747746,
  1043218387439248771336867919424070590670599678585152746639513536848055472655788436530800046596800114033377135222295957827299674557210807090393813259064254856315028251104426901618607309413978637045268627064857789449470678297582668865072687278405606905720850343013444592172833894472036189576045939089339037598581226578556957312990878810680609591000135529178028581644962217787707283716028053278482798713175952553585679,
  417613945304444316652059334801894638297494095744365778551549774483979543611155396280657990589518958999454508599118747743684997209830825649641646883958708247498077247562587394228013116404166313667751822964092634027371018229818399081537212899612717468349384178024668506251734193714837839594362253677158769220473794787414539700812329544912868774558968983568680576401274350302844386469779377024631489284190389643052268,
  986797688532281196473261214072760472072858221986685982760086664099972844320134445268361776503237588831433388902021331175011613468084364186148325056068883224350019454656154442750559613349396562921191821667289315879671683277532877791876579863535984775045562374472373437858943535555189329177667126891686084821557785204262088459888797356665655251170357543727060303730752976602227509419490535964835822818694595328443100,
  137780467495794810038771908595246680769343198131751074780711098030485572809475]

private def p482_model : ClippedChartReplay 64 67 8 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p482_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980940340167/5000000000000:ℚ),(44526889039/1250000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p482_tree : ScopedClippedTree 67 8 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103842361967969035647704099552493284431849774415219631495278069110413098969630664780176128074643566276311014956491107037191399925180364664873881143115364794351185517676931899017080307172986973537194414551368247868321170259267251047805181329703043 (-44686297797834909/12500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102986824459912614788880353344782056148189553243145820087030282297646913678163124556716977726318386262816700073924401037736682354467458803421043706181085289658247484437475364625584945036779192423331565113527786581965435838783635302850045767852163 (-446739802609580451/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102986824459912614788880353344782056148189553243145820087030282297646913678163124556716977726318386262816700073924401037736682354467458803420929244616593988665480165930302515602509306988998762000017859005481095729076083497501444842415770662596739 (-446739803622664441/125000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106317862326175504950765356552233239379402522710014579804794011130242265665848627259425641699674753631147489738486030596943893220460165621628116841443828063003290744137666478999722932811959668544064959898839749470096732784939782302543196776825093 (-447219379560173523/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107892451421864854809838308190457233058447142463352909127593337555508027504618023276458758885454845958419332762501619843160118427887860805302287758693822515090089559883391815991396805649110837310757527817719581367990880550475143131418006788243717 (-447446073055505367/125000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097638634086909334381595589925216212107053767679117106289799615141550108116236118567119131700722995148947273224129605874064885902322285700782385406807631664996006781877772714390253272118316599559903987155069894299439378597267524272048926184337539 (-178387925099763677/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3099513023362764523291484910585945637903883951852856322303825830515437685707871596041012858909362866038038804437923309992248146271085177113084602494765101589894331688569192667899847735682469016340932806961413419365003654418004998835051216505929989 (-892479348868926453/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3070593454063393953353330986423391302304266944723298326157257379385020595402487562103416260930571502720706868427976135102260412489719909129563317366752256083708538244550458225766566518395941818150417517956899773007602013473494122623712861286924419 (-176830437402300873/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085610499786455270257043442946554037881801252886982022369259516283399471407885637335922131734099017652190945686500242094387588863234256678349533099684333287745275450584295825835716579056776453956954622024481707352166545504411480064064204349374725 (-444238112379539239691/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078787089360972044853767723878802270783280344173748976335580134399533767504109501161403781715151364512490500202945829317678330411375965929070818454930072806630794599464589809121371661114208199384029972878575314857502402536735094619637706499555590 (-2216278732283987/625000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104008359061643294197835168012175853658108874933557538349770935274810296702597777173542288950243879052502386212590591423156089520743614273667164865044333105261755278608276423450765316794684796511741854778191881970974523929991458065881154412609798 (-893773739861342681/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105232929493469198171612068051107096056024203364496391324331964715647091242043799568396146131962409354541505813386523495110299015384637690886743730653253218368008038849561278409089458558014421447884156797426799794827501674281480130190804014596358 (-894126365412734997/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730211720293243872939534757059390913401838660132838240377706980028600291170470699667438955018834475976293058834002970030565709005016405373552038679963990705657979845466071523433357040729647647434521304433009209928588173771014 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098612138147178807774656539890313528281338407087617525936961039362646521472980267629887026449832419006843418037078971109734905006441496471904138740336392324230037333881364096021913415674916580630053640349420795513356926862032376106975323023319168 (-892219944455128761/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648746377387284807845338105742384819333933047851336469422488271424281953450894942682343917898767509590226461927709267999853129217396640417870273243147285038159995847735601386704313515501388754125121114247789261604841688858752 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982372603048728718257738682635944188778851342651467179169216083549017823712441684490515375274414796514610356494652507140549200836191338372652468608113806220843842028927267293565796133691161888868354877228849068119786815226119 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195288977771808529560407498283329266303510782308126885643296607270376690848338881556403824437270352582599159578920792962560309804912039425880842800016129052003128247448486453814957302702179251815195209067918749618716063826183 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p482_cap_checked : ∀ j,ClippedCapPowers.Valid (p482_model.capPower j) (p482_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p482_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤67) (j : Fin n) :
    Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p482_supportThrough32 : ∀ j : Fin 32,((p482_model.core.support (p482_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p482_model.core.support (p482_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p482_supportThrough64 : ∀ j : Fin 32,((p482_model.core.support (p482_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p482_model.core.support (p482_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p482_supportThrough67 : ∀ j : Fin 3,((p482_model.core.support (p482_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 3,((p482_model.core.support (p482_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p482_support_checked : ∀ j,((p482_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p482_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p482_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p482_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p482_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h67 : j.val<67
  · let offset : Fin 3 := ⟨j.val-64,by omega⟩
    have atIndex : p482_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p482_supportThrough67 offset
    rwa [atIndex] at valid
  omega

private def p482_packedTree0 : ScopedClippedTree 67 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103842361967969035647704099552493284431849774415219631495278069110413098969630664780176128074643566276311014956491107037191399925180364664873881143115364794351185517676931899017080307172986973537194414551368247868321170259267251047805181329703043 (-44686297797834909/12500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102986824459912614788880353344782056148189553243145820087030282297646913678163124556716977726318386262816700073924401037736682354467458803421043706181085289658247484437475364625584945036779192423331565113527786581965435838783635302850045767852163 (-446739802609580451/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102986824459912614788880353344782056148189553243145820087030282297646913678163124556716977726318386262816700073924401037736682354467458803420929244616593988665480165930302515602509306988998762000017859005481095729076083497501444842415770662596739 (-446739803622664441/125000000000000000:ℚ) true)))

private theorem p482_packedTree0OK : p482_packedTree0.check p482_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p482_packedTree1 : ScopedClippedTree 67 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106317862326175504950765356552233239379402522710014579804794011130242265665848627259425641699674753631147489738486030596943893220460165621628116841443828063003290744137666478999722932811959668544064959898839749470096732784939782302543196776825093 (-447219379560173523/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107892451421864854809838308190457233058447142463352909127593337555508027504618023276458758885454845958419332762501619843160118427887860805302287758693822515090089559883391815991396805649110837310757527817719581367990880550475143131418006788243717 (-447446073055505367/125000000000000000:ℚ) true))

private theorem p482_packedTree1OK : p482_packedTree1.check p482_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p482_packedTree2 : ScopedClippedTree 67 8 :=
  .split 0 true p482_packedTree0 p482_packedTree1

private theorem p482_packedTree2OK : p482_packedTree2.check p482_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree0OK,p482_packedTree1OK⟩

private def p482_packedTree3 : ScopedClippedTree 67 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097638634086909334381595589925216212107053767679117106289799615141550108116236118567119131700722995148947273224129605874064885902322285700782385406807631664996006781877772714390253272118316599559903987155069894299439378597267524272048926184337539 (-178387925099763677/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3099513023362764523291484910585945637903883951852856322303825830515437685707871596041012858909362866038038804437923309992248146271085177113084602494765101589894331688569192667899847735682469016340932806961413419365003654418004998835051216505929989 (-892479348868926453/250000000000000000:ℚ) true))

private theorem p482_packedTree3OK : p482_packedTree3.check p482_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p482_packedTree4 : ScopedClippedTree 67 8 :=
  .split 2 true p482_packedTree2 p482_packedTree3

private theorem p482_packedTree4OK : p482_packedTree4.check p482_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree2OK,p482_packedTree3OK⟩

private def p482_packedTree5 : ScopedClippedTree 67 8 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3070593454063393953353330986423391302304266944723298326157257379385020595402487562103416260930571502720706868427976135102260412489719909129563317366752256083708538244550458225766566518395941818150417517956899773007602013473494122623712861286924419 (-176830437402300873/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3085610499786455270257043442946554037881801252886982022369259516283399471407885637335922131734099017652190945686500242094387588863234256678349533099684333287745275450584295825835716579056776453956954622024481707352166545504411480064064204349374725 (-444238112379539239691/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3078787089360972044853767723878802270783280344173748976335580134399533767504109501161403781715151364512490500202945829317678330411375965929070818454930072806630794599464589809121371661114208199384029972878575314857502402536735094619637706499555590 (-2216278732283987/625000000000000:ℚ) true))

private theorem p482_packedTree5OK : p482_packedTree5.check p482_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p482_packedTree6 : ScopedClippedTree 67 8 :=
  .split 1 true p482_packedTree4 p482_packedTree5

private theorem p482_packedTree6OK : p482_packedTree6.check p482_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree4OK,p482_packedTree5OK⟩

private def p482_packedTree7 : ScopedClippedTree 67 8 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3104008359061643294197835168012175853658108874933557538349770935274810296702597777173542288950243879052502386212590591423156089520743614273667164865044333105261755278608276423450765316794684796511741854778191881970974523929991458065881154412609798 (-893773739861342681/250000000000000000:ℚ) true)

private theorem p482_packedTree7OK : p482_packedTree7.check p482_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p482_packedTree8 : ScopedClippedTree 67 8 :=
  .split 1 false p482_packedTree6 p482_packedTree7

private theorem p482_packedTree8OK : p482_packedTree8.check p482_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree6OK,p482_packedTree7OK⟩

private def p482_packedTree9 : ScopedClippedTree 67 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3105232929493469198171612068051107096056024203364496391324331964715647091242043799568396146131962409354541505813386523495110299015384637690886743730653253218368008038849561278409089458558014421447884156797426799794827501674281480130190804014596358 (-894126365412734997/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730211720293243872939534757059390913401838660132838240377706980028600291170470699667438955018834475976293058834002970030565709005016405373552038679963990705657979845466071523433357040729647647434521304433009209928588173771014 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p482_packedTree9OK : p482_packedTree9.check p482_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p482_packedTree10 : ScopedClippedTree 67 8 :=
  .split 2 false p482_packedTree8 p482_packedTree9

private theorem p482_packedTree10OK : p482_packedTree10.check p482_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree8OK,p482_packedTree9OK⟩

private def p482_packedTree11 : ScopedClippedTree 67 8 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098612138147178807774656539890313528281338407087617525936961039362646521472980267629887026449832419006843418037078971109734905006441496471904138740336392324230037333881364096021913415674916580630053640349420795513356926862032376106975323023319168 (-892219944455128761/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648746377387284807845338105742384819333933047851336469422488271424281953450894942682343917898767509590226461927709267999853129217396640417870273243147285038159995847735601386704313515501388754125121114247789261604841688858752 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982372603048728718257738682635944188778851342651467179169216083549017823712441684490515375274414796514610356494652507140549200836191338372652468608113806220843842028927267293565796133691161888868354877228849068119786815226119 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195288977771808529560407498283329266303510782308126885643296607270376690848338881556403824437270352582599159578920792962560309804912039425880842800016129052003128247448486453814957302702179251815195209067918749618716063826183 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p482_packedTree11OK : p482_packedTree11.check p482_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p482_packedTree12 : ScopedClippedTree 67 8 :=
  .split 0 false p482_packedTree10 p482_packedTree11

private theorem p482_packedTree12OK : p482_packedTree12.check p482_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p482_packedTree10OK,p482_packedTree11OK⟩

private theorem p482_tree_checked : p482_tree.check p482_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p482_tree=p482_packedTree12 from rfl]
  exact p482_packedTree12OK

private theorem p482_numeric300PositiveNoncyclic301d100To151d50Off12MaxTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p482_model.core.parameters p X p482_model.core.orders p482_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p482_model.core.signs i (p482_model.core.orders i 0))
    (bank : p482_tree.BanksSound p482_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p482_model.core.orders p482_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p482_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p482_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p482_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p482_cap_checked,fun j => Fin.elim0 j⟩ ranges p482_tree bank p482_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off12MaxTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p482_model.core.parameters.k:ℝ) (p482_model.core.parameters.A:ℝ)
      (p482_model.core.parameters.d:ℝ) (pairOrbitRow P) p482_model.core.orders p482_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p482_model.core.orders p482_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p482_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p482_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p482_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p482_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p482_model.core.parameters.firstTail:ℝ)+(p482_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p482_model.core.signs i (p482_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p482_numeric300PositiveNoncyclic301d100To151d50Off12MaxTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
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

theorem exclude300PositiveNoncyclic301d100To151d50Off12MaxCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off12MaxTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p486_supportWords : Array ℕ := #[898808202481938501180559329330609150500122217972365089385334315983095628744365988625572072709925730417803605382245153524527054490456504579040097865557567042235687020869653318249639715956029773762622877969869501454091881271892624471029692318066397766650548709307924100739604024166108796417912028902992719774594327142210473508344713758845178593841137950042140728277918769405970602111942647019187438579118861734266837,
  845422582073661579660392278297904198678415238697351415416635923917352366949345039250801802921424585967937666739709194995655554297645809033457595933465885633953424952995442631243447897941239824317509032012395376301794417378217879735651243039328660212306102706835680259857443095695032581003740872715355327584484792993068162247864404653152416169913322581866579490507281263796718486863622289398500734948485436517038806,
  835246545606687927032412786950392484815049675116970630936276892136931474228512991210587565996030842428532230273720926436268737292506174226425409733693297217793910344085124421600390129056172919900615830071250985042338642628296510380555590814186932647002678521644026036609614339501720694023355372347996883375502076693835738486426061880292139824546909432004584697976741461500607123990130639507566738285980207774084720,
  441149001906255905789110635651869020177494973733828216477660639786362419211132731722312590596558739011126831059580875035620391152579407731647685632047029817572242534263175688728326736418541760766530130440717793372699838488254162288913108431826240451621345506611124360621652018893128495095326132748068816871881251457966618949139727385346608189329483713352550662397861899504064128872472968084896201706120036633243944,
  824796687717668307982727678878125866805334218855807848123836078752201360915314616795619917762716020786581577158952797863568852817]

private def p486_model : ClippedChartReplay 64 69 8 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) p486_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6351195259/1250000000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(-31832590929/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2490441983027/2500000000000:ℚ),(2786453947/78125000000:ℚ),(6343102851/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9924033276631/10000000000000:ℚ),(44526889039/1250000000000:ℚ),(44134132441/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4980940340167/5000000000000:ℚ),(44526889039/1250000000000:ℚ),(3143364369/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(597790709/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(597790709/312500000000:ℚ),(597790709/312500000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(597790709/312500000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩]]
  bank := ![]

private def p486_tree : ScopedClippedTree 69 8 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107218252650065584818754232143959664441112604769352687869564962310125850304793960404530120049994565693740346122353834880305701577266438240509128618484867022771941092024786541077250177613406761918630199490418240704743834597058037147082396007399680 (-894698026334540319/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107728173425661244725431198155195487740285351176004250932174287063503062443184695550590288069270131058933470567647837441396289269407135605668378766754517621331287948697583248135993568383702935150808838226226938061143330809192925316604979615629569 (-447422408432672973/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107818842793789195962684883213132418165787375043041577314480547897923230719748461663579475561319576731601194445254673298356056277775400465605264086473432212741745726574463628606920464365042957503670953477022776853056154912126769567177687555899651 (-223717733967593289081/62500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102873832871592657184271425858377908938845300788510448729931314862586460318644768452767559366003943847468820671637096606350797231182868140791361507230655124189702414081039686438399266955899472179772286720591432314710661414580612977952094909472898 (-111680883380959160209/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103727781516834778589801583194942045836564755627357755921374106348762785905687478315471298797717019239452690255092035898191792132105191771628483192218499746883495445659670177695891341911089339576379662769764110422707915148133727714042273217695874 (-44684647757764926237/12500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3096208553366507672364445812850605224432062799387070333588660505117960599606713928923760832642537269460543060535194259172142189410924283352195972250392808369273610090604701718294324982407827948384830339692888576693911781059129002520542867008729344 (-891527843987492909/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088823258537328959309588629465773529285834249791676801909863565216586209997843357936197059047897018600543876106099543925279954367225655454017938839646456103236939535447257840443875689761389762285146757756285317104465628951885551977936718174847106 (-444700654851681421/125000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106302650918250089503343555781069013990026161282945766512498126814506873012033956333320312590936137943198367729633261232464843904239206494158767815309803595972107603621767296453689130008213136694465400426762017805000469603985721435572937075720448 (-894434369840160417/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098587992641790984181862712946322132393015148247752260228863301380364293664161947985875743030818267637205509538421813763181880797089152715863368304240771828032571494120868476882815693061287462225393006660173669680618634670443314525630471231565954 (-892212990808375341/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094396312068922083125924916492718553207364713081863981237774644309098137988011707006637616591797451771256744179958839697336938545937526197579823487479922757100930610502245087834760517561372820612755092315697183667476233853816292528702375647510790 (-445503012390731943/125000000000000000:ℚ) true))))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3108068216114806181054092238679178209130801957038220995846774968444275225515916151783893683801839425828279283319850413383522473256134749754635482614335254803464398079105863781259517413833727578367395722062033848460194663931839468216090954820485382 (-894942769489219629/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3064165227680783758024053198386984261746489827042455982495893212119185092334851224096704814959656398995080649145828932345716021039161276440482016927932794725314340565733792641617274229416282761019292244731530634067919805982110781501067336130494726 (-882301233154317073/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730176420118760020219882307603217144900627634003640086865537814543888817912630552613905684805343387716232127943145780427797832279649336346805413539053811617374440174119768055366530727948613318919145452891797875901419108696326 (-222687306965601687/62500000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107647349797593570947495239141916339806345746937450435757595661498126266130628043802357321167856740158111567858508263721989718653553419842617059053378340272324737415574519843867825809157400115280788385636833907018676816895627737136650831497527559 (-894821558174785401/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648753437422181578391275178237664822960802185006157649589062678768792527539201540517286569933607262017481996088544582296721779205025896730107564479637954913453956034742146059843939363682503167038484837417519863909012605436032 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982440379383737715476724875652510890030060468873803143233698143007719879451668918737423673594651592309896858682241268228347146990701150355199047668286734030282795480378162174496114676354790255859981570165139910942617435635975 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195291801785767237778531504455935610902538096502376200373830324742815528075121443670982791976495957606466558920559533792274863635925089652795009175894281142197338757095687039009650429162803238837211305670658501657782532440327 (-888377812585896627/250000000000000000:ℚ) true))))

private theorem p486_cap_checked : ∀ j,ClippedCapPowers.Valid (p486_model.capPower j) (p486_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def p486_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤69) (j : Fin n) :
    Fin 69 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p486_supportThrough32 : ∀ j : Fin 32,((p486_model.core.support (p486_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p486_model.core.support (p486_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p486_supportThrough64 : ∀ j : Fin 32,((p486_model.core.support (p486_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((p486_model.core.support (p486_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p486_supportThrough69 : ∀ j : Fin 5,((p486_model.core.support (p486_supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 5,((p486_model.core.support (p486_supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p486_support_checked : ∀ j,((p486_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p486_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p486_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : p486_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p486_supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h69 : j.val<69
  · let offset : Fin 5 := ⟨j.val-64,by omega⟩
    have atIndex : p486_supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := p486_supportThrough69 offset
    rwa [atIndex] at valid
  omega

private def p486_packedTree0 : ScopedClippedTree 69 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107218252650065584818754232143959664441112604769352687869564962310125850304793960404530120049994565693740346122353834880305701577266438240509128618484867022771941092024786541077250177613406761918630199490418240704743834597058037147082396007399680 (-894698026334540319/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107728173425661244725431198155195487740285351176004250932174287063503062443184695550590288069270131058933470567647837441396289269407135605668378766754517621331287948697583248135993568383702935150808838226226938061143330809192925316604979615629569 (-447422408432672973/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107818842793789195962684883213132418165787375043041577314480547897923230719748461663579475561319576731601194445254673298356056277775400465605264086473432212741745726574463628606920464365042957503670953477022776853056154912126769567177687555899651 (-223717733967593289081/62500000000000000000:ℚ) true)))

private theorem p486_packedTree0OK : p486_packedTree0.check p486_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def p486_packedTree1 : ScopedClippedTree 69 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3102873832871592657184271425858377908938845300788510448729931314862586460318644768452767559366003943847468820671637096606350797231182868140791361507230655124189702414081039686438399266955899472179772286720591432314710661414580612977952094909472898 (-111680883380959160209/31250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3103727781516834778589801583194942045836564755627357755921374106348762785905687478315471298797717019239452690255092035898191792132105191771628483192218499746883495445659670177695891341911089339576379662769764110422707915148133727714042273217695874 (-44684647757764926237/12500000000000000000:ℚ) true))

private theorem p486_packedTree1OK : p486_packedTree1.check p486_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p486_packedTree2 : ScopedClippedTree 69 8 :=
  .split 0 true p486_packedTree0 p486_packedTree1

private theorem p486_packedTree2OK : p486_packedTree2.check p486_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree0OK,p486_packedTree1OK⟩

private def p486_packedTree3 : ScopedClippedTree 69 8 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3096208553366507672364445812850605224432062799387070333588660505117960599606713928923760832642537269460543060535194259172142189410924283352195972250392808369273610090604701718294324982407827948384830339692888576693911781059129002520542867008729344 (-891527843987492909/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3088823258537328959309588629465773529285834249791676801909863565216586209997843357936197059047897018600543876106099543925279954367225655454017938839646456103236939535447257840443875689761389762285146757756285317104465628951885551977936718174847106 (-444700654851681421/125000000000000000:ℚ) true))

private theorem p486_packedTree3OK : p486_packedTree3.check p486_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p486_packedTree4 : ScopedClippedTree 69 8 :=
  .split 2 true p486_packedTree2 p486_packedTree3

private theorem p486_packedTree4OK : p486_packedTree4.check p486_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree2OK,p486_packedTree3OK⟩

private def p486_packedTree5 : ScopedClippedTree 69 8 :=
  .split 2 true
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3106302650918250089503343555781069013990026161282945766512498126814506873012033956333320312590936137943198367729633261232464843904239206494158767815309803595972107603621767296453689130008213136694465400426762017805000469603985721435572937075720448 (-894434369840160417/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3098587992641790984181862712946322132393015148247752260228863301380364293664161947985875743030818267637205509538421813763181880797089152715863368304240771828032571494120868476882815693061287462225393006660173669680618634670443314525630471231565954 (-892212990808375341/250000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094396312068922083125924916492718553207364713081863981237774644309098137988011707006637616591797451771256744179958839697336938545937526197579823487479922757100930610502245087834760517561372820612755092315697183667476233853816292528702375647510790 (-445503012390731943/125000000000000000:ℚ) true))

private theorem p486_packedTree5OK : p486_packedTree5.check p486_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def p486_packedTree6 : ScopedClippedTree 69 8 :=
  .split 1 true p486_packedTree4 p486_packedTree5

private theorem p486_packedTree6OK : p486_packedTree6.check p486_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree4OK,p486_packedTree5OK⟩

private def p486_packedTree7 : ScopedClippedTree 69 8 :=
  .leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3108068216114806181054092238679178209130801957038220995846774968444275225515916151783893683801839425828279283319850413383522473256134749754635482614335254803464398079105863781259517413833727578367395722062033848460194663931839468216090954820485382 (-894942769489219629/250000000000000000:ℚ) true)

private theorem p486_packedTree7OK : p486_packedTree7.check p486_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def p486_packedTree8 : ScopedClippedTree 69 8 :=
  .split 1 false p486_packedTree6 p486_packedTree7

private theorem p486_packedTree8OK : p486_packedTree8.check p486_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree6OK,p486_packedTree7OK⟩

private def p486_packedTree9 : ScopedClippedTree 69 8 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3064165227680783758024053198386984261746489827042455982495893212119185092334851224096704814959656398995080649145828932345716021039161276440482016927932794725314340565733792641617274229416282761019292244731530634067919805982110781501067336130494726 (-882301233154317073/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3093504465138524256080730176420118760020219882307603217144900627634003640086865537814543888817912630552613905684805343387716232127943145780427797832279649336346805413539053811617374440174119768055366530727948613318919145452891797875901419108696326 (-222687306965601687/62500000000000000:ℚ) true))

private theorem p486_packedTree9OK : p486_packedTree9.check p486_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def p486_packedTree10 : ScopedClippedTree 69 8 :=
  .split 2 false p486_packedTree8 p486_packedTree9

private theorem p486_packedTree10OK : p486_packedTree10.check p486_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree8OK,p486_packedTree9OK⟩

private def p486_packedTree11 : ScopedClippedTree 69 8 :=
  .split 1 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3107647349797593570947495239141916339806345746937450435757595661498126266130628043802357321167856740158111567858508263721989718653553419842617059053378340272324737415574519843867825809157400115280788385636833907018676816895627737136650831497527559 (-894821558174785401/250000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3091613171404204244310648753437422181578391275178237664822960802185006157649589062678768792527539201540517286569933607262017481996088544582296721779205025896730107564479637954913453956034742146059843939363682503167038484837417519863909012605436032 (-890204649934268007/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3105690339655406274380982440379383737715476724875652510890030060468873803143233698143007719879451668918737423673594651592309896858682241268228347146990701150355199047668286734030282795480378162174496114676354790255859981570165139910942617435635975 (-447129030624199791/125000000000000000:ℚ) true))
  (.leaf (![] : Fin 0 → Row 16) (decodeClippedLeaf 16 3085268711952907328272195291801785767237778531504455935610902538096502376200373830324742815528075121443670982791976495957606466558920559533792274863635925089652795009175894281142197338757095687039009650429162803238837211305670658501657782532440327 (-888377812585896627/250000000000000000:ℚ) true)))

private theorem p486_packedTree11OK : p486_packedTree11.check p486_model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def p486_packedTree12 : ScopedClippedTree 69 8 :=
  .split 0 false p486_packedTree10 p486_packedTree11

private theorem p486_packedTree12OK : p486_packedTree12.check p486_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p486_packedTree10OK,p486_packedTree11OK⟩

private theorem p486_tree_checked : p486_tree.check p486_model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  rw [show p486_tree=p486_packedTree12 from rfl]
  exact p486_packedTree12OK

private theorem p486_numeric300PositiveNoncyclic301d100To151d50Off20MaxTeicagkgckGrouped4Support16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p486_model.core.parameters p X p486_model.core.orders p486_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p486_model.core.signs i (p486_model.core.orders i 0))
    (bank : p486_tree.BanksSound p486_model p X ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false))
    (ranges : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains X p486_model.core.orders p486_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p486_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,p486_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p486_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p486_cap_checked,fun j => Fin.elim0 j⟩ ranges p486_tree bank p486_tree_checked

theorem exclude300PositiveNoncyclic301d100To151d50Off20MaxTeicagkgckGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (p486_model.core.parameters.k:ℝ) (p486_model.core.parameters.A:ℝ)
      (p486_model.core.parameters.d:ℝ) (pairOrbitRow P) p486_model.core.orders p486_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) p486_model.core.orders p486_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p486_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p486_model.core.parameters.k := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p486_model.core.parameters.d := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p486_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p486_model.core.parameters.firstTail:ℝ)+(p486_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (50/101 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/201 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p486_model.core.signs i (p486_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p486_numeric300PositiveNoncyclic301d100To151d50Off20MaxTeicagkgckGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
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
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · constructor
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
                · intro region
                  intro j
                  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                  change rowOk _
                  fin_cases j
                  · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                    have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                      congr 1
                      funext i
                      fin_cases i <;> decide +kernel
                    rw [h]
                    exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
  · constructor
    · constructor
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · exact fun _ j => Fin.elim0 j
    · constructor
      · exact fun _ j => Fin.elim0 j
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

theorem exclude300PositiveNoncyclic301d100To151d50Off20MaxCoverTeicagkgck {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic301d100To151d50Off20MaxTeicagkgckGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordered : OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ)
      (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(507721500000000000000000/574873863926305944011023:ℚ), (3427/3729:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(50000/60013:ℚ), (3125/3729:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (start : (tailRatioRanges (1:ℚ)).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (confined : ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have bdiag0_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 0+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Diag0MinCover P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) start
  have boff01_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off01MinCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff01_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off01MaxCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff02_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 0 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off02MinCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff10_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off10MinCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have bdiag1_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 1+(4266993/5000000 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Diag1MinCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 2+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off12MinCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off12MaxCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff20_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic301d100To151d50Off20MaxCoverTeicagkgck P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨bdiag0_min, boff01_min, boff01_max, boff02_min, boff10_min, bdiag1_min, boff12_min, boff12_max, boff20_max⟩

#print axioms solution
