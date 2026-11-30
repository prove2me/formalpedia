-- Prove2me | Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
-- name    : GlobalTheory.Dec.IsFdegG.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:56:02.990057+00:00
-- url     : https://prove2.me/theorems/457c8f62-dc63-5bee-b7fa-cd7beda2d98c
-- title:
--   Is Fdeg G: unique
-- statement:
--   The Is Fdeg G construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L170-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L170-L179

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec

theorem GlobalTheory.Dec.IsFdegG.unique {G H : Type} [MeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
    {μ : Measure G} {σ : G → (H →L[ℂ] H)} {d d' : ℝ} (h : IsFdegG μ σ d) (h' : IsFdegG μ σ d') : d = d' := by sorry
