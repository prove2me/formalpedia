-- Prove2me | Theorems.hex_05.hex_53.Thm_GlobalTheory_Dec_isHaarSub_univ
-- name    : GlobalTheory.Dec.isHaarSub_univ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:21:06.512569+00:00
-- url     : https://prove2.me/theorems/0553e36b-4236-5c4c-8dd7-1cd50f82a783
-- title:
--   Dec: is Haar Sub univ
-- statement:
--   The Dec construction uses the is Haar Sub univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/HermitianFormUnitaryOneOne.lean#L181-L184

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

theorem GlobalTheory.Dec.isHaarSub_univ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] : IsHaarSub (Set.univ : Set G) μ := by sorry
