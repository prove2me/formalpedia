-- Prove2me | solution 1 for MeasurableSet.exists_measurable_section_right
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:52:28.994731+00:00
-- url     : https://prove2.me/submissions/68012b0c-3ed7-4f20-8fc1-c9ca4e86d316

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Theorems.hex_3a.hex_9e.Thm_MeasurableSet_isMeasurableAnalytic
import Theorems.hex_9b.hex_01.Thm_MeasureTheory_IsMeasurableAnalytic_exists_measurable_section_right
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}
open MeasureTheory
theorem solution {𝓨 : Type*}
    {m𝓨 : MeasurableSpace 𝓨} [StandardBorelSpace 𝓨] [Nonempty 𝓨] {s : Set (Ω × 𝓨)}
    (hs : MeasurableSet s) (μ : Measure Ω) [SFinite μ] :
    ∃ (τ : Ω → 𝓨) (A : Set Ω), Measurable τ ∧ MeasurableSet A ∧ (∀ ω ∈ A, (ω, τ ω) ∈ s) ∧
      A =ᵐ[μ] Prod.fst '' s :=
  hs.isMeasurableAnalytic.exists_measurable_section_right μ
