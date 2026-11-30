-- Prove2me | solution 1 for Kyprianou.Ch06.snActualDescendingHeightTriplet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:50:19.216032+00:00
-- url     : https://prove2.me/submissions/ddc3c8b2-6737-4672-8fea-342c0089cc16

import Theorems.hex_9f.hex_6c.Thm_Kyprianou_Ch06_snActualDescendingExponentNormalisation
import Theorems.hex_91.hex_10.Thm_Kyprianou_Ch06_snFiniteMeanNegativeTailKernel
import Theorems.hex_71.hex_c8.Thm_Kyprianou_Ch06_integratedNegativeTailLevyMeasure
import Theorems.hex_a0.hex_8a.Thm_Kyprianou_Ch06_nnrealKilledTripletUnique
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Set Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Ldown : NNReal → Omega → NNReal)
    (b mu : Real) (sigma2 : NNReal) (nu : Measure Real)
    (nuDesc : Measure NNReal)
    (driftDesc killDesc : NNReal)
    (hatKappa : Complex → Complex)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧
      (∫ omega, X 1 omega ∂P) = mu ∧ 0 < mu)
    (hDescLocal : IsAdmissibleLocalTimeAtMaximum P F
      (fun t omega => -X t omega) Ldown)
    (hDescMeasure : nuDesc {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nuDesc) < ⊤)
    (hDescLaw : ∀ (t : NNReal) (beta : Complex), 0 ≤ beta.re →
      (∫ omega,
        let tau := inverseLocalTime Ldown t omega
        if tau = ⊤ then (0 : Complex)
        else Complex.exp (-beta *
          (↑(runningMaximum (fun s w => -X s w)
            (tau.untopD 0) omega) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * hatKappa beta))
    (hHatTriplet : ∀ beta : NNReal,
      hatKappa (↑(beta : Real) : Complex) =
        (↑((killDesc : Real) +
          (driftDesc : Real) * (beta : Real)) : Complex) +
        ↑((∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(beta : Real) * (y : Real)))
          ∂nuDesc).toReal))
    (hTail : ((∫⁻ x in Set.Iio (-1 : Real),
      nu (Set.Iio x) ∂volume) < ⊤)) :
    (∃ c : Real, 0 < c ∧
      (∀ theta : Real,
        hatKappa (Complex.I * (↑theta : Complex)) =
          (↑c : Complex) *
            ((↑mu : Complex) +
              Complex.I * (↑(theta * (sigma2 : Real) / 2) : Complex) +
              ∫ x in Set.Iio (0 : Real),
                (1 - Complex.exp (Complex.I *
                   (↑(theta * x) : Complex))) *
                (↑((nu (Set.Iio x)).toReal) : Complex) ∂volume)) ∧
      (∀ A : Set NNReal, MeasurableSet A →
        nuDesc A =
          ENNReal.ofReal c *
            (∫⁻ y in A ∩ Set.Ioi (0 : NNReal),
              nu (Set.Iio (-(y : Real))) ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))) ∧
      (driftDesc : Real) = c * ((sigma2 : Real) / 2) ∧
      (killDesc : Real) = c * mu) := by
  obtain ⟨c,hc,himag,hreal⟩ :=
    snActualDescendingExponentNormalisation P X F Ldown b mu sigma2 nu hatKappa
      hX hTriplet hNoPositiveJumps hMean hDescLocal hDescLaw hTail
  obtain ⟨hfin,hker⟩ :=
    snFiniteMeanNegativeTailKernel P X b mu sigma2 nu hX hTriplet hNoPositiveJumps hMean
  obtain ⟨m,hm,hm0,hmInt,hmLap⟩ := integratedNegativeTailLevyMeasure nu c hc hfin hker
  let k := Real.toNNReal (c*mu)
  let d := Real.toNNReal (c*((sigma2:ℝ)/2))
  have hk : (k:ℝ) = c*mu := Real.coe_toNNReal _ (mul_nonneg hc.le hMean.2.2.le)
  have hd : (d:ℝ) = c*((sigma2:ℝ)/2) := Real.coe_toNNReal _
    (mul_nonneg hc.le (div_nonneg sigma2.coe_nonneg (by norm_num)))
  have heq (q : ℝ) (hq : 0 ≤ q) :
      (killDesc:ℝ) + (driftDesc:ℝ)*q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1-Real.exp (-q*(y:ℝ))) ∂nuDesc).toReal =
      (k:ℝ) + (d:ℝ)*q +
        (∫⁻ y : NNReal, ENNReal.ofReal (1-Real.exp (-q*(y:ℝ))) ∂m).toReal := by
    have hq' : (Real.toNNReal q : ℝ) = q := Real.coe_toNNReal _ hq
    have h := hHatTriplet (Real.toNNReal q)
    rw [hq',hreal q hq] at h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at hh
    rw [hk,hd,hmLap q hq]
    linear_combination -hh
  obtain ⟨hkill,hdrift,hmeasure⟩ :=
    nnrealKilledTripletUnique killDesc driftDesc k d nuDesc m
      hDescMeasure.1 hm0 hDescMeasure.2 hmInt heq
  refine ⟨c,hc,himag,?_,?_,?_⟩
  · intro A hA
    rw [hmeasure,hm A hA]
  · rw [hdrift,hd]
  · rw [hkill,hk]


