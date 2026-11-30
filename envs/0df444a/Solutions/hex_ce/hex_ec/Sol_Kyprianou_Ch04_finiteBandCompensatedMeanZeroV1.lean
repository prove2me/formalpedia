-- Prove2me | solution 1 for Kyprianou.Ch04.finiteBandCompensatedMeanZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:58:17.45535+00:00
-- url     : https://prove2.me/submissions/87548f25-acc0-48cb-825c-560d661949b2

import Theorems.hex_10.hex_8b.Thm_Kyprianou_Ch02_completedPoissonFiltrationExistsGeneralV1
import Theorems.hex_89.hex_e1.Thm_Kyprianou_Ch02_compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- A finite compensated band is integrable with mean zero, by the existing time martingale and its zero initial value. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (N : PoissonRandomMeasure.{0,0,0} P ν)
    (B : Set ℝ) (hB : MeasurableSet B) (hf : ν B < ⊤)
    (hi : Integrable (fun x : ℝ => x) (ν.restrict B)) (t : NNReal) :
    let D (B : Set ℝ) (w : Ω) := (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    Integrable (D B) P ∧ (∫ w, D B w ∂P) = 0 := by
  intro D
  obtain ⟨F,hF⟩ := Kyprianou.Ch02.completedPoissonFiltrationExistsGeneralV1 P ν N
  have h := Kyprianou.Ch02.compensatedFiniteRegionMartingaleUnderCompletedFiltrationV1
    P ν N B hB hf hi F hF
  have h0 := h.2 0 t (show (0 : NNReal) ≤ t from bot_le)
  have he := integral_congr_ae h0
  rw [integral_condExp (F.le 0)] at he
  refine ⟨h.integrable t,?_⟩
  simpa [D] using he
