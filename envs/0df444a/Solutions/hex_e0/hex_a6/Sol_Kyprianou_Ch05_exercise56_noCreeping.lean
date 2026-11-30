-- Prove2me | solution 1 for Kyprianou.Ch05.exercise56_noCreeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:49.198663+00:00
-- url     : https://prove2.me/submissions/a91acade-439a-468e-b6cc-abcc55413160

import Mathlib
import Theorems.hex_9f.hex_45.Thm_Kyprianou_Ch05_exercise56_stableLevyDensity
import Theorems.hex_a9.hex_db.Thm_Kyprianou_Ch01_stableGammaNegativeRecurrence
import Theorems.hex_de.hex_6a.Thm_Kyprianou_Ch01_stableGammaIntegral
import Theorems.hex_0e.hex_a9.Thm_Kyprianou_Ch05_stableLevyDeficitOfGamma
import Theorems.hex_af.hex_31.Thm_Kyprianou_Ch05_positiveLevyDeficitIntegrable
import Theorems.hex_33.hex_56.Thm_Kyprianou_Ch05_creepingEquivalenceDensity
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

/-- Exercise 5.6, all four parts, in the stable regime 0<alpha<1. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (alpha : Real) (hAlpha : 0 < alpha ∧ alpha < 1)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hStablePhi : ∀ theta : Real, 0 ≤ theta → Phi theta = theta ^ alpha)
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
  (∀ x : Real, 0 < x → creepingProbability P Y death x = 0)
 := by
  have hPiEq := exercise56_stableLevyDensity P Y Yleft death d Pi Phi U alpha
    hAlpha hKilled hTriplet hLaplaceLaw hStablePhi hPotential hLeft
  have hg : 0 < -Real.Gamma (-alpha) := by
    rw [Kyprianou.Ch01.stableGammaNegativeRecurrence alpha hAlpha.1 hAlpha.2]
    have h := Real.Gamma_pos_of_pos (sub_pos.mpr hAlpha.2)
    exact neg_pos.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos h) hAlpha.1)
  have hTripletCopy := hTriplet
  obtain ⟨_, _, _, hm, hPhi⟩ := hTripletCopy
  have hdef := (stableLevyDeficitOfGamma alpha 1 hAlpha.1 hAlpha.2
    zero_lt_one hg (Kyprianou.Ch01.stableGammaIntegral alpha 1
      hAlpha.1 hAlpha.2 zero_lt_one)).2
  have h1 := hPhi 1 zero_le_one
  rw [hStablePhi 1 zero_le_one, Real.one_rpow, zero_add, mul_one, hPiEq] at h1
  rw [Real.one_rpow] at hdef
  have hd : d = 0 := by linarith
  have hInf : Pi (Set.Ioi (0 : Real)) = ⊤ := by
    by_contra hn
    letI : IsFiniteMeasure (Pi.restrict (Set.Ioi (0 : Real))) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hn⟩
    let M := (Pi (Set.Ioi (0 : Real))).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    let t := (M + 1) ^ (1 / alpha)
    have ht : 0 < t := Real.rpow_pos_of_pos (by linarith) _
    have hpow : t ^ alpha = M + 1 := by
      dsimp [t]
      rw [← Real.rpow_mul (by linarith : 0 ≤ M + 1)]
      have he : 1 / alpha * alpha = 1 := by field_simp [ne_of_gt hAlpha.1]
      rw [he, Real.rpow_one]
    have hb := integral_mono
      (positiveLevyDeficitIntegrable Pi hm t ht)
      (integrable_const (1 : Real))
      (fun z => sub_le_self 1 (Real.exp_pos _).le)
    have hc := hPhi t ht.le
    rw [hStablePhi t ht.le, hpow, zero_add, hd, zero_mul, zero_add] at hc
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.restrict_apply_univ] at hb
    change _ ≤ M at hb
    linarith
  exact (creepingEquivalenceDensity P Y Yleft death 0 d Pi Phi hKilled
    hTriplet (by simpa using hLaplaceLaw) hLeft hInf U hPotential).1 hd
