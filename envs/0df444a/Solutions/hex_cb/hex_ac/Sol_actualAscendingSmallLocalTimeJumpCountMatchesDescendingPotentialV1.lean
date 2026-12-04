-- Prove2me | solution 1 for actualAscendingSmallLocalTimeJumpCountMatchesDescendingPotentialV1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:48:06.802164+00:00
-- url     : https://prove2.me/submissions/2b243e2b-c11a-4e45-a7d4-85c3f495a441
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Theorems.hex_da.hex_e3.Thm_restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
import Theorems.hex_4a.hex_01.Thm_shortKilledJumpCountRateIdentifiesIntensityV1
import Theorems.hex_4e.hex_ac.Thm_actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (Uhat : Measure (NNReal × Real))
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hXTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
      P F (fun t omega => -X t omega) Ldown)
    (hWienerHopfScale :
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Lup 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) *
      Real.log
        (∫ omega,
          let tau := Kyprianou.Ch06.inverseLocalTime Ldown 1 omega
          if tau = ⊤ then (0 : Real)
          else Real.exp (-((tau.untopD (0 : NNReal) : NNReal) : Real)) ∂P) = 1)
    (hUhat : ∀ B : Set (NNReal × Real), MeasurableSet B →
      Uhat B =
        ∫⁻ s : Real in Set.Ici 0,
          P {omega | let tau :=
            Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
            tau ≠ ⊤ ∧
            ((tau.untopD 0),
             Kyprianou.Ch06.runningMaximum
                (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ B}
          ∂volume) :
    ∀ (At : Set NNReal) (Ah : Set ℝ),
      MeasurableSet At → MeasurableSet Ah →
      (∀ h : ℝ, h ∈ Ah → 0 < h) →
      Tendsto (fun h : Real =>
        ENNReal.ofReal (1 / h) *
          (∫⁻ omega,
            (∑' s : NNReal,
              if 0 < s ∧ s ≤ Real.toNNReal h then
                let tau := Kyprianou.Ch06.inverseLocalTime Lup s omega
                let tauLeft :=
                  Kyprianou.Ch06.inverseLocalTimeLeft Lup s omega
                if tau ≠ ⊤ ∧ tauLeft ≠ ⊤ ∧
                    ((tau.untopD 0 - tauLeft.untopD 0),
                     Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega -
                     sSup {a : Real | ∃ r : NNReal, r < s ∧
                       (Kyprianou.Ch06.inverseLocalTime Lup r omega) ≠ ⊤ ∧
                       a = Kyprianou.Ch06.runningMaximum X
                         ((Kyprianou.Ch06.inverseLocalTime Lup r omega).untopD 0) omega})
                      ∈ {zh | zh.1 ∈ At ∧ zh.2 ∈ Ah}
                then (1 : ENNReal) else 0
              else 0) ∂P))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds (∫⁻ zt : NNReal × ℝ in {zt | zt.1 ∈ At ∧ 0 ≤ zt.2},
         Pi {z : ℝ | z - zt.2 ∈ Ah} ∂Uhat)) := by
  obtain ⟨N, eta,hsigma,heta,hKernel,hCount⟩ := actualAscendingBivariateJumpRatesAndCommonRenewalKernelV1
    P X F Lup Ldown b sigma2 Pi Uhat hX hNonCompound hXTriplet hUp hDown hWienerHopfScale hUhat
  letI : SigmaFinite Pi := hsigma
  intro At Ah ht hh hpos
  obtain ⟨U,hU,hF,hC⟩ := hKernel At ht
  have hRect := restrictedVigonConvolutionDeterminesPositiveJumpRectanglesV1
    U Uhat N Pi At ht hU hF hC Ah hh hpos
  rw [← hRect]
  exact shortKilledJumpCountRateIdentifiesIntensityV1 eta heta
    (N {p | p.1 ∈ At ∧ p.2 ∈ Ah}) _ (hCount At Ah ht hh hpos)
