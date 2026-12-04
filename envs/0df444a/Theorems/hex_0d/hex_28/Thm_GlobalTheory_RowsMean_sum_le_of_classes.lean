-- Prove2me | Theorems.hex_0d.hex_28.Thm_GlobalTheory_RowsMean_sum_le_of_classes
-- name    : GlobalTheory.RowsMean.sum_le_of_classes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:45:46.374232+00:00
-- url     : https://prove2.me/theorems/0d285601-9feb-5820-b453-2b3ba59b1f2a
-- title:
--   Rows Mean: sum le of classes
-- statement:
--   The Rows Mean construction uses the sum le of classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsMeanBoundOfGenusMean.lean#L122-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowsMeanBoundOfGenusMean.lean#L122-L135

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsGenusWeightedSumComparisonStatement
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseLatticeConstructionHoldsStatement
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_5a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsMeanBoundOfGenusMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.HermitianLatticesTheory GlobalTheory.Mass
open GlobalTheory GlobalTheory.RowsMean

theorem GlobalTheory.RowsMean.sum_le_of_classes {ι α : Type} (s : Finset ι) (L : ι → α) (G : α → Set α) (P : α → Prop)
    (hP : ∀ i ∈ s, P (L i)) (hG : ∀ a b, P a → P b → (G a = G b ↔ a ∈ G b))
    (F w : ι → ℝ≥0∞) (b : ℝ≥0∞)
    (hcl : ∀ i₀ ∈ s, ∑ i ∈ s.filter (fun i => L i ∈ G (L i₀)), F i ≤
      (∑ i ∈ s.filter (fun i => L i ∈ G (L i₀)), w i) * b) :
    ∑ i ∈ s, F i ≤ (∑ i ∈ s, w i) * b := by sorry
