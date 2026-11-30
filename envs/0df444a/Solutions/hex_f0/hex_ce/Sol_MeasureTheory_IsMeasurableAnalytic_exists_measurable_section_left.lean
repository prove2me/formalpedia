-- Prove2me | solution 1 for MeasureTheory.IsMeasurableAnalytic.exists_measurable_section_left
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:35:46.864132+00:00
-- url     : https://prove2.me/submissions/a2018565-c430-4643-ae7b-e2db7ae7cb40

import Definitions.hex_8e.hex_ab.Def_BrownianMotion_Choquet_AnalyticSet_F002
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_ea.hex_c1.Thm_MeasureTheory_IsMeasurableAnalytic_isPavingAnalytic
import Theorems.hex_8d.hex_e4.Thm_MeasureTheory_IsPavingAnalytic_exists_measurable_section_left
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (𝓨 × Ω)}
    (hs : IsMeasurableAnalytic s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (τ ω, ω) ∈ s) ∧
      A =ᵐ[μ] Prod.snd '' s :=
  hs.isPavingAnalytic.exists_measurable_section_left μ
