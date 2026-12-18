-- Prove2me | Theorems.hex_1f.hex_75.Thm_GlobalTheory_CxForm_HolAtlas_HSm_cup_mem_fil
-- name    : GlobalTheory.CxForm.HolAtlas.HSm.cup_mem_fil
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:52:45.948512+00:00
-- url     : https://prove2.me/theorems/1f753781-738a-537b-bb2c-3023ec9d2468
-- title:
--   HSm: cup mem fil
-- statement:
--   The HSm construction uses the cup mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L147-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L147-L151

import Mathlib
import Definitions.hex_eb.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DifferentiableAtDirD
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M M' M'' : Type} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace M''] {n n' n'' : ℕ}
  (A : HolAtlas M n) (A' : HolAtlas M' n') (A'' : HolAtlas M'' n'')
variable {A}
open GlobalTheory.CxForm.HolAtlas.HSm

theorem GlobalTheory.CxForm.HolAtlas.HSm.cup_mem_fil {p q k l : ℕ} {c : A.HSm k} {c' : A.HSm l} (hc : c ∈ fil A p k) (hc' : c' ∈ fil A q l) :
    cup A k l c c' ∈ fil A (p + q) (k + l) := by sorry
