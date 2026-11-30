-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledClockFiniteInfiniteActivityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:47:21.497177+00:00
-- url     : https://prove2.me/submissions/374c417a-2b7d-4e8b-9226-b7ea67f76731

import Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
import Theorems.hex_f5.hex_f1.Thm_Kyprianou_Ch05_unkilledPassageAlmostSureInfiniteV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Remove killing using a constant infinite death clock and subtract the killing rate from the Laplace exponent. The verified zero-killing finite-passage result gives finite underlying passage clocks. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (x : ℝ) (hx : 0 < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ (x : ℝ) (f : NNReal → ℝ), 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    ∀ᵐ w ∂P, T (x,fun t => Y t w) ≠ ⊤ := by
  let death0 : Omega → WithTop NNReal := fun _ => ⊤
  let Phi0 : ℝ → ℝ := fun θ => Phi θ - eta
  have hK0 : IsKilledSubordinator P Y death0 0 := by
    refine ⟨hKilled.1,le_rfl,measurable_const,fun _ _ => rfl,?_,?_⟩
    · intro t
      have he : {w : Omega | (t : WithTop NNReal) < death0 w} = univ := by
        ext w
        change ((t : WithTop NNReal) < ⊤) ↔ True
        exact iff_true_intro (WithTop.coe_lt_top t)
      rw [he,measure_univ]
      simp
    · exact indepFun_const_left (μ := P) (⊤ : WithTop NNReal) (fun w t => Y t w)
  have hTrip0 : IsKilledLaplaceTriplet 0 d Pi Phi0 := by
    refine ⟨le_rfl,hTriplet.2.1,hTriplet.2.2.1,hTriplet.2.2.2.1,?_⟩
    intro θ hθ
    dsimp [Phi0]
    rw [hTriplet.2.2.2.2 θ hθ]
    ring
  have hLap0 (t : NNReal) (θ : ℝ) (hθ : 0 ≤ θ) :
      (∫ w, Real.exp (-θ*Y t w) ∂P) = Real.exp (-(t : ℝ)*(Phi0 θ-0)) := by
    simpa [Phi0] using hLaplaceLaw t θ hθ
  obtain ⟨U,hU⟩ := canonicalKilledPotentialFamilyV1 P Y death0 0 hK0
  have hf := unkilledPassageAlmostSureInfiniteV1 P Y death0 0 d Pi Phi0
    hK0 hTrip0 hLap0 hInfinite U hU rfl x
  filter_upwards [hf,hKilled.1.2] with w hw hm
  have hz : Y 0 w = 0 := congrFun hKilled.1.1.start_zero w
  have hclock := strictKilledClockFromUnkilledV1 Y death0 x w (T (x,fun t => Y t w))
    (hT x _ hx hm hz)
  intro hn
  have htop : strictUpcrossing Y death0 x w = ⊤ := by
    rw [hclock,hn]
    split_ifs <;> rfl
  exact hw htop
