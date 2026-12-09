-- Prove2me | solution 1 for Noba2021.Bridges.completedSpectrallyNegativeCoreWithChapterEight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:00.169113+00:00
-- url     : https://prove2.me/submissions/90baf1e9-762f-46e5-b9c4-0a4e4f8c7cf6

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_b6.hex_d7.Thm_Noba2021_Bridges_levyProcessToChapterSixSource
import Theorems.hex_09.hex_f5.Thm_Noba2021_Bridges_targetedTripletToChapterSixWithChapterEight
import Theorems.hex_1c.hex_4d.Thm_Noba2021_Bridges_rawLevyProcessCompletionTransfer
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P) (hM : ∀ t, Measurable (X t))
    (S : LevyKhintchineTriple) (hneg : S.levyMeasure (Ici 0)=0)
    (hChar : ∀ t ξ, charFun (P.map (X t)) ξ =
      Complex.exp (((t:ℝ):ℂ)*Kyprianou.Ch01.levyTripleExponent S ξ)) :
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (L : SpectrallyNegativeLevy P.completion F),
      (∀ᵐ ω ∂P.completion, ∀ t, L.X t ω=X t ω) ∧
      L.c=S.drift ∧ L.σ^2=(S.gaussianVariance:ℝ) ∧ L.ν=S.levyMeasure := by
  letI : IsProbabilityMeasure P.completion := ⟨by change P univ=1; exact measure_univ⟩
  have hS := Noba2021.Bridges.levyProcessToChapterSixSource P X hX hM
  have hT := Noba2021.Bridges.rawLevyProcessCompletionTransfer P X hS
  have hTc := Noba2021.Bridges.targetedTripletToChapterSixWithChapterEight P.completion X hT.1.1 S
    (fun t ξ => by rw [hT.2 t]; exact hChar t ξ)
  exact Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram P.completion
    X S.drift S.gaussianVariance S.levyMeasure hT.1 hTc hneg
