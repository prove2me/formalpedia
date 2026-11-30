-- Prove2me | solution 1 for Kyprianou.Ch05.exercise57InteriorSufficiencyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:54:16.86883+00:00
-- url     : https://prove2.me/submissions/e5a83a35-c865-401a-b14c-fecb9253a728

import Theorems.hex_7b.hex_f1.Thm_Kyprianou_Ch05_dynkinLampertiReflectedLawV1
import Theorems.hex_55.hex_c0.Thm_Kyprianou_Ch05_dynkinLampertiDensityTestIntegralV1
import Theorems.hex_19.hex_d9.Thm_Kyprianou_Ch05_scaledPassageReflectTestV1
import Theorems.hex_7f.hex_a1.Thm_Kyprianou_Ch05_dynkinLampertiJointWeakLimit
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch05

open Set
/-- The limit is the reflected and swapped Dynkin-Lamperti density law. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * Phi theta))
    (hPotential : IsKilledPotentialFamily P Y death U)
    (hLeft : IsLeftLimitVersion P Y Yleft) :
(∀ atZero : Bool, ∀ alpha : Real,
     0 < alpha → alpha < 1 →
     (if atZero then RegularlyVaryingAtZero Phi alpha
      else RegularlyVaryingAtInfinity Phi alpha) →
     ∃ mu : Measure (Real × Real),
       IsProbabilityMeasure mu ∧
       (¬∃ z : Real × Real, mu = Measure.dirac z) ∧
       (∀ f : Real × Real → Real, IsBoundedContinuousTest f →
         Tendsto
           (fun x : Real =>
             ∫ omega in {omega : Omega | PassageFinite Y death x omega},
               f (Yleft (passageFiniteTime Y death x omega) omega / x,
                  passageOvershoot Y death x omega / x) ∂P)
           (if atZero then atTop else nhdsWithin (0 : Real) (Set.Ioi 0))
           (nhds (∫ z : Real × Real, f z ∂mu)))) := by
  intro atZero alpha ha hb hRV
  let D := ((volume.restrict (Ioi (0 : Real))).prod
    (volume.restrict (Ioc (0 : Real) 1))).withDensity
    (fun p : Real × Real => ENNReal.ofReal (dynkinLampertiDensity alpha p.1 p.2))
  let T : Real × Real → Real × Real := fun p => (1-p.2,p.1)
  let mu := D.map T
  have hm : Measurable T := by fun_prop
  have hmu := dynkinLampertiReflectedLawV1 alpha ha hb
  refine ⟨mu,hmu.1,hmu.2,?_⟩
  intro f hf
  let g : Real × Real → Real := fun p => f (T p)
  have hg : IsBoundedContinuousTest g := by
    refine ⟨hf.1.comp (by fun_prop : Continuous T),?_⟩
    obtain ⟨M,hM,hbnd⟩ := hf.2
    exact ⟨M,hM,fun p => hbnd (T p)⟩
  have htarget : (∫ z, f z ∂mu) = dynkinLampertiTestIntegral alpha g := by
    change (∫ z, f z ∂D.map T) = _
    rw [integral_map hm.aemeasurable hf.1.aestronglyMeasurable]
    exact dynkinLampertiDensityTestIntegralV1 alpha ha hb g hg
  rw [htarget]
  have hor : RegularlyVaryingAtZero Phi alpha ∨ RegularlyVaryingAtInfinity Phi alpha := by
    cases atZero
    · exact Or.inr hRV
    · exact Or.inl hRV
  have h15 := dynkinLampertiJointWeakLimit P Y Yleft death d Pi Phi hKilled hTriplet
    hLaplaceLaw hLeft U hPotential alpha ⟨ha,hb⟩ hor
  let l : Filter Real := if atZero then atTop else nhdsWithin (0 : Real) (Ioi 0)
  have hp : ∀ᶠ x in l, 0 < x := by
    cases atZero
    · exact self_mem_nhdsWithin
    · exact eventually_gt_atTop 0
  have hlim : Tendsto (fun x => scaledPassageTestExpectation P Y Yleft death x g)
      l (nhds (dynkinLampertiTestIntegral alpha g)) := by
    cases atZero
    · exact h15.2 hRV g hg
    · exact h15.1 hRV g hg
  apply hlim.congr'
  filter_upwards [hp] with x hx
  exact (scaledPassageReflectTestV1 P Y Yleft death hKilled x hx f).symm
