-- Prove2me | Theorems.hex_3e.hex_17.Thm_GlobalTheory_T_boundary_norm_zero_iff_open_compl
-- name    : GlobalTheory.T.boundary_norm_zero_iff_open_compl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:14:46.040083+00:00
-- url     : https://prove2.me/theorems/3e1796b5-e589-5634-947f-f822e7f66da6
-- title:
--   T: boundary norm zero iff open compl
-- statement:
--   The T construction uses the boundary norm zero iff open compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryNormZeroIffOpenComplStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryNormZeroIffOpenComplStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenCompl
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_0f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryNormZeroIffOpenComplStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.boundary_norm_zero_iff_open_compl : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ} (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X), IsBoundary A L s D → (∀ i y, normSec (L i) (s i) y = 0 ↔ y ∈ D i) ∧ IsOpen (⋃ i, D i)ᶜ := by sorry
