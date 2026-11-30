-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:56:14.639266+00:00
-- url     : https://prove2.me/submissions/16c9bee0-b45e-4af8-97e6-58258bbe0f14

import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_9c.hex_c7.Thm_Kyprianou_Ch06_Bridges_spectralRepresentativePreservesDrift
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (b : ℝ) (s2 : NNReal) (nu : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b s2 nu)
    (hNeg : nu (Ici 0) = 0) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = b ∧ L.σ ^ 2 = (s2 : ℝ) ∧ L.ν = nu := by
  rcases hX with ⟨hm,hz,hl,hi,hr⟩
  let Z : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hZ := Kyprianou.Ch06.realLevyComponentsToPublished P X hm hz hl hi hr
  have he := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hz
  obtain ⟨T,hb,hs2,hnu,hLK⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b s2 nu hm hT
  have hZLK (t : NNReal) (xi : ℝ) :
      charFun (P.map (Z t)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    have hmap : P.map (Z t) = P.map (X t) := by
      apply Measure.map_congr
      filter_upwards [he] with w hw
      exact hw t
    rw [hmap,hLK]
  have hmZ (t : NNReal) : Measurable (Z t) := by
    by_cases ht : t = 0
    · simp [Z,ht]
    · simpa [Z,ht] using hm t
  obtain ⟨F,hF⟩ := Kyprianou.Ch03.completedNaturalFiltrationExistsV1 P Z hmZ
  obtain ⟨Y,L,hY,hLX,hLnu,hLs,hLc⟩ :=
    Kyprianou.Ch06.Bridges.spectralRepresentativePreservesDrift
      P F Z hZ hF T hZLK (by rw [hnu]; exact hNeg)
  refine ⟨F,L,?_,hLc.trans hb,hLs.trans (congrArg (fun x : NNReal => (x : ℝ)) hs2),hLnu.trans hnu⟩
  filter_upwards [hY,he] with w hw hew
  intro t
  rw [hLX,hw t]
  exact hew t
