-- Prove2me | solution 1 for Noba2021.Bridges.completedCoreWithUsualRiskWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:39:53.090184+00:00
-- url     : https://prove2.me/submissions/f5a5201c-2bc3-414a-a3db-122b6ed06e62

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_c9.hex_2e.Thm_Noba2021_Bridges_completedSpectrallyNegativeCoreWithChapterEight
import Theorems.hex_90.hex_13.Thm_Noba2021_Bridges_classicalLevyUsualFiltration
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t))
    (S : LevyKhintchineTriple) (hneg : S.levyMeasure (Ici 0)=0)
    (hUBV : ¬ (S.gaussianVariance=0 ∧
        ∫⁻ y in Ioo (-1 : ℝ) 0, ENNReal.ofReal |y| ∂S.levyMeasure < ⊤))
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (L : SpectrallyNegativeLevy P.completion F),
      (∀ᵐ ω ∂P.completion, ∀ t, L.X t ω=X t ω) ∧
      L.c=S.drift ∧ L.σ^2=(S.gaussianVariance:ℝ) ∧ L.ν=S.levyMeasure ∧
      ¬ L.BoundedVariation ∧ Noba2018.Periodic.RiskModel L ∧ Renaud2019.Parisian.UsualRiskModel L := by
  letI : IsProbabilityMeasure P.completion := ⟨by change P univ=1; exact measure_univ⟩
  obtain ⟨F,L,hEq,hc,hs,hν⟩ := Noba2021.Bridges.completedSpectrallyNegativeCoreWithChapterEight P X hX hM S hneg hChar
  obtain ⟨G,Y,hY,hYc,hYσ,hYν,hRC,hNull⟩ := Noba2021.Bridges.classicalLevyUsualFiltration P.completion F L
  letI : G.IsRightContinuous := hRC
  have hVar : ¬ Y.BoundedVariation := by
    rintro ⟨h0,hBV⟩
    apply hUBV
    have H := (congrArg (fun z : ℝ => z^2) hYσ).trans hs
    rw [h0,zero_pow (by decide : (2:ℕ)≠0)] at H
    exact ⟨by exact_mod_cast H.symm,by simpa only [hYν,hν] using hBV⟩
  have hMon : ¬ Y.HasMonotonePaths := fun h => hVar h.1
  have hRisk : Noba2018.Periodic.RiskModel Y := ⟨hMon,hRC,hNull⟩
  have hReg : Renaud2019.Parisian.UsualRiskModel Y := by
    refine ⟨hMon,?_,hNull⟩
    intro t
    rw [iInf_subtype]
    change G t = ⨅ i > t, G i
    rw [← Filtration.rightCont_eq G t]
    exact (congrArg (fun H : Filtration ℝ≥0 _ => H t) (Filtration.IsRightContinuous.eq (𝓕:=G))).symm
  exact ⟨G,Y,hY.symm ▸ hEq,hYc.trans hc,
    (congrArg (fun z : ℝ => z^2) hYσ).trans hs,hYν.trans hν,hVar,hRisk,hReg⟩
