-- Prove2me | solution 1 for stablePowerTripleRectangleFromActualQuintupleLawV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:29:16.953237+00:00
-- url     : https://prove2.me/submissions/7d541772-d47d-4a5c-a2b8-441b0bdd6972

import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_a5.hex_8a.Thm_noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
import Theorems.hex_91.hex_0a.Thm_stableSpatialPowerShapeFromQuintupleKernelV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem tripleKernelAbsorbQuintupleSupportRestrictionsV1
    (x : ℝ) (Au Av Ay : Set ℝ) (hy : MeasurableSet Ay) (K : ℝ → ℝ → ℝ → ENNReal) :
    (∫⁻ y : ℝ in (Ay ∩ Icc 0 x) ∩ Icc 0 x,
      (∫⁻ v : ℝ in (Av ∩ Ici 0) ∩ Ici y,
        (∫⁻ u : ℝ in (Au ∩ Ioi 0) ∩ Ioi 0, K y v u ∂volume) ∂volume) ∂volume)
      = ∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0, K y v u ∂volume) ∂volume) ∂volume := by
  simp only [inter_assoc,inter_self]
  apply setLIntegral_congr_fun (hy.inter measurableSet_Icc)
  intro y yy
  have hv : Ici (0:ℝ) ∩ Ici y = Ici y :=
    inter_eq_right.mpr (Ici_subset_Ici.mpr yy.2.1)
  dsimp only
  rw [hv]

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup Ldown : NNReal → Omega → NNReal)
    (b : Real) (sigma2 : NNReal)
    (Pi : Measure Real)
    (U Uhat : Measure (NNReal × Real))
    (Psi : Real → Complex)
    (kappaUp kappaDown : Complex → Complex)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum
       P F (fun t omega => -X t omega) Ldown)
    (hUPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       U C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hUhatPotential : ∀ C : Set (NNReal × Real), MeasurableSet C →
       Uhat C = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Ldown (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           ((tau.untopD 0),
            Kyprianou.Ch06.runningMaximum
              (fun t omega => -X t omega) (tau.untopD 0) omega) ∈ C}
          ∂volume)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ omega, Complex.exp
        (Complex.I * (↑(theta * X t omega) : Complex)) ∂P) =
       Complex.exp (-(↑(t : Real) : Complex) * Psi theta))
    (hUpCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Lup t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (Complex.I * (theta : Complex) *
            (↑(Kyprianou.Ch06.runningMaximum X
              (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaUp (-(Complex.I * (theta : Complex)))))
    (hDownCharacteristic : ∀ (t : NNReal) (theta : Real),
      (∫ omega,
        let tau := Kyprianou.Ch06.inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp
          (-(Complex.I * (theta : Complex)) *
            (↑(Kyprianou.Ch06.runningMaximum
              (fun s w => -X s w) (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-((t : Real) : Complex) *
          kappaDown (Complex.I * (theta : Complex))))
    (hWienerHopfNormalisation : ∀ theta : Real,
      kappaUp (-(Complex.I * (theta : Complex))) *
        kappaDown (Complex.I * (theta : Complex)) = Psi theta)
    [SFinite Pi]
    (a d α C E J : ℝ) (hC : 0 < C) (hE : 0 < E) (hJ : 0 < J)
    (hUpDensity : U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (C*u^(a-1))))
    (hDownDensity : Uhat.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun u : ℝ => ENNReal.ofReal (E*u^(d-1))))
    (hJumpDensity : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun z : ℝ => ENNReal.ofReal (J*z^(-α-1))))
    (hOver : ∀ x : ℝ, 0 < x → ∀ᵐ w ∂P, let death : Omega → WithTop NNReal := fun _ => ⊤
      Kyprianou.Ch05.PassageFinite X death x w →
        0 < X (Kyprianou.Ch05.passageFiniteTime X death x w) w - x) :
    ∀ x : ℝ, 0 < x →
      ∀ (Au Av Ay : Set ℝ), MeasurableSet Au → MeasurableSet Av → MeasurableSet Ay →
      P {w | let death : Omega → WithTop NNReal := fun _ => ⊤
        let t := Kyprianou.Ch05.passageFiniteTime X death x w
        Kyprianou.Ch05.PassageFinite X death x w ∧
        X t w-x ∈ Au ∧ x-Xleft t w ∈ Av ∧
          x-Kyprianou.Ch07.maximumBeforeUpcrossing X x w ∈ Ay}
      = ENNReal.ofReal (C*E*J) *
        (∫⁻ y : ℝ in Ay ∩ Icc 0 x,
          (∫⁻ v : ℝ in Av ∩ Ici y,
            (∫⁻ u : ℝ in Au ∩ Ioi 0,
              ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(d-1)/((v+u)^(1+α))) ∂volume) ∂volume) ∂volume) := by
  classical
  have hD : SigmaFinite (Uhat.map Prod.snd) := by
    rw [hDownDensity]
    infer_instance
  haveI : SigmaFinite Uhat := SigmaFinite.of_map Uhat measurable_snd.aemeasurable hD
  intro x hx Au Av Ay hu hv hy
  rw [noCreepingTripleEventEqualsSupportedQuintupleRectangleV1 P X Xleft x hx hX hLeft Au Av Ay (hOver x hx)]
  have hQ := Kyprianou.Ch07.quintupleFirstPassageLaw P X Xleft F Lup Ldown b sigma2 Pi
    U Uhat Psi kappaUp kappaDown hX hNonCompound hTriplet hLeft hUp hDown
    hUPotential hUhatPotential hPsi hUpCharacteristic hDownCharacteristic hWienerHopfNormalisation
    x hx univ univ (Au ∩ Ioi 0) (Av ∩ Ici 0) (Ay ∩ Icc 0 x) MeasurableSet.univ
    MeasurableSet.univ (hu.inter measurableSet_Ioi) (hv.inter measurableSet_Ici)
    (hy.inter measurableSet_Icc) (fun u hu' => hu'.2) (fun v hv' => hv'.2) (fun y hy' => hy'.2)
  simp only [mem_univ, true_and] at hQ
  simp only [mem_univ, true_and]
  rw [hQ]
  rw [stableSpatialPowerShapeFromQuintupleKernelV1 U Uhat Pi a d α C E J hC hE hJ
    hUpDensity hDownDensity hJumpDensity x (Au ∩ Ioi 0) (Av ∩ Ici 0) (Ay ∩ Icc 0 x)
      (hu.inter measurableSet_Ioi) (hv.inter measurableSet_Ici) (hy.inter measurableSet_Icc)]
  rw [tripleKernelAbsorbQuintupleSupportRestrictionsV1 x Au Av Ay hy
    (fun y v u => ENNReal.ofReal ((x-y)^(a-1)*(v-y)^(d-1)/((v+u)^(1+α))))]
