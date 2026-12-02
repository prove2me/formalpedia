-- Prove2me | solution 1 for Kyprianou.Ch04.stationaryWorkloadGeometricConvolution
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:13:26.705155+00:00
-- url     : https://prove2.me/submissions/a01b5945-fac7-4cd9-9db9-8e3d5ec4fb30
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Mathlib.MeasureTheory.Group.Convolution
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_46.hex_0c.Thm_Kyprianou_Ch04_stationaryWorkloadGeometricConvolutionV2
import Theorems.hex_97.hex_00.Thm_Kyprianou_Ch04_stationaryWorkloadRhoOneDivergenceV1
open MeasureTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Theorem 4.10 (p. 100): weak workload limit, atom, geometric convolution and transient regime. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (hBV : L.BoundedVariation)
    (hd : 0 < L.drift) :
    let rho : ENNReal :=
      (∫⁻ y : Real, ENNReal.ofReal (-y) ∂L.ν) /
        ENNReal.ofReal L.drift
    let eta : Measure Real :=
      ((volume : Measure Real).restrict (Set.Ioi 0)).withDensity
        (fun x : Real =>
          L.ν (Set.Iio (-x)) /
            (ENNReal.ofReal L.drift * rho))
    let convPow : Nat → Measure Real :=
      Nat.rec (Measure.dirac (0 : Real))
        (fun _ mu => mu.conv eta)
    (0 < rho → rho < 1 →
      ∃ mu : Measure Real,
        IsProbabilityMeasure mu ∧
        IsProbabilityMeasure eta ∧
        mu {0} = 1 - rho ∧
        (∀ B : Set Real, MeasurableSet B →
          mu B =
            ∑' n : Nat,
              ((1 - rho) * rho ^ n) * (convPow n B)) ∧
        (∀ w : Real, 0 ≤ w →
          let supX : NNReal → Omega → Real := fun t omega =>
            sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)
          let W : NNReal → Omega → Real := fun t omega =>
            max w (supX t omega) - L.X t omega
          ∀ f : BoundedContinuousFunction Real Real,
            Tendsto
              (fun t : NNReal =>
                ∫ omega, f (W t omega) ∂P)
              atTop
              (nhds (∫ x : Real, f x ∂mu)))) ∧
    (1 ≤ rho →
      (∀ w : Real, 0 ≤ w →
        let supX : NNReal → Omega → Real := fun t omega =>
          sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)
        let W : NNReal → Omega → Real := fun t omega =>
          max w (supX t omega) - L.X t omega
        ∀ᵐ omega : Omega ∂P,
          Tendsto (fun t : NNReal => W t omega) atTop atTop) ∧
      ¬ ∃ mu : Measure Real,
        IsProbabilityMeasure mu ∧
        mu (Set.Ici (0 : Real)) = 1 ∧
        (∀ (t : NNReal) (f : BoundedContinuousFunction Real Real),
          (∫ w in Set.Ici (0 : Real),
            (∫ omega,
              f (max w
                (sSup ((fun s : NNReal => L.X s omega) '' Set.Iic t)) -
                L.X t omega) ∂P) ∂mu) =
          ∫ w, f w ∂mu))  := by
  intro rho eta convPow
  have hV2 := Kyprianou.Ch04.stationaryWorkloadGeometricConvolutionV2 P F L hBV hd
  obtain ⟨hA, -, hns, hgt⟩ := hV2
  have hC := Kyprianou.Ch04.stationaryWorkloadRhoOneDivergenceV1 P F L hBV hd
  refine ⟨hA, fun h1le => ⟨?_, hns h1le⟩⟩
  intro w hw
  by_cases h1 : rho = 1
  · exact hC h1 w hw
  · have hgt1 : (1 : ENNReal) < rho := lt_of_le_of_ne h1le (Ne.symm h1)
    exact hgt hgt1 w hw
