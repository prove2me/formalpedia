-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_6_StableNoCreepingPointHitting
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:29:29.262567+00:00
-- url     : https://prove2.me/submissions/0eec3eb3-ce8e-4c9a-903b-722cb84e400c

import Theorems.hex_5e.hex_82.Thm_symmetricStableCannotCreepInEitherDirectionV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.Tactic
import Theorems.hex_91.hex_92.Thm_symmetricStableHitsEveryPointV1
open ProbabilityTheory MeasureTheory Filter Set Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (Psi : Real → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * Psi theta)) :
    let upCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P X (fun _ => (⊤ : WithTop NNReal)) 1
    let downCreeps : Prop :=
      0 < Kyprianou.Ch05.creepingProbability
        P (fun t omega => -X t omega)
          (fun _ => (⊤ : WithTop NNReal)) 1
    let finiteVariationJumpMass : Prop :=
      (∫⁻ x : Real in {x | |x| < 1},
        ENNReal.ofReal |x| ∂Pi) < ⊤
    let canonicalDrift : Real :=
      b - ∫ x : Real in {x | |x| < 1}, x ∂Pi
    (∀ alpha : Real, 1 < alpha → alpha < 2 →
       (∃ c : Real, 0 < c ∧ ∀ theta : Real,
         Psi theta = ((c * |theta| ^ alpha : Real) : Complex)) →
       (¬ upCreeps ∧ ¬ downCreeps ∧
         ∀ x : Real, 0 < P {omega : Omega |
           ∃ t : NNReal, 0 < t ∧ X t omega = x})) := by

  dsimp only
  intro α hα₁ hα₂ h
  obtain ⟨c,hc,hStable⟩ := h
  obtain ⟨hU,hD⟩ := symmetricStableCannotCreepInEitherDirectionV1
    P X b sigma2 Pi Psi hX hTriplet hPsi α c hα₂ hStable
  exact ⟨hU,hD,symmetricStableHitsEveryPointV1 P X hX Psi hPsi α c hα₁ hα₂ hc hStable⟩
