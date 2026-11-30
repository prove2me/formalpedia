-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledPotentialKeyRenewalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:40:10.393421+00:00
-- url     : https://prove2.me/submissions/6ac7559a-6fa7-486e-98fa-1cf6df62a138

import Theorems.hex_0e.hex_f3.Thm_Kyprianou_Ch05_unkilledPotentialLocalFiniteV1
import Theorems.hex_fc.hex_b2.Thm_Kyprianou_Ch05_subordinatorPotentialRenewalLimits
import Theorems.hex_04.hex_99.Thm_Kyprianou_Ch05_blackwellUniformTruncatedIntervalBound
import Theorems.hex_a8.hex_70.Thm_Kyprianou_Ch05_keyRenewalFromBlackwellMeasurableDRI
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Key renewal convergence for the unkilled potential. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y 1) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P)
    (hNonLattice : NonLatticeMeasure (U 0))
    (h : Real → Real) (hm : Measurable h) (hDRI : DirectlyRiemannIntegrable h) :
    Tendsto (fun x : Real => ∫ v in Icc 0 x, h (x-v) ∂(U 0)) atTop
      (nhds ((∫ t in Ici 0, h t ∂volume) / (∫ w, Y 1 w ∂P))) := by
  have hf := unkilledPotentialLocalFiniteV1 P Y death hKilled U hPotential
    hFiniteMean hPositiveMean
  have hb := (subordinatorPotentialRenewalLimits P Y death hKilled U hPotential
    hFiniteMean hPositiveMean).1 hNonLattice
  exact keyRenewalFromBlackwellMeasurableDRI (U 0) _ hPositiveMean hf hb
    (blackwellUniformTruncatedIntervalBound (U 0) _ hPositiveMean hf hb) h hm hDRI
