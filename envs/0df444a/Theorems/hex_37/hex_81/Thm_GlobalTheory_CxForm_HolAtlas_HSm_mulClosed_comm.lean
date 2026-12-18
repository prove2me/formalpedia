-- Prove2me | Theorems.hex_37.hex_81.Thm_GlobalTheory_CxForm_HolAtlas_HSm_mulClosed_comm
-- name    : GlobalTheory.CxForm.HolAtlas.HSm.mulClosed_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T22:57:05.576995+00:00
-- url     : https://prove2.me/theorems/3781d38a-9fe9-5ac5-9a2f-b3ae091c020a
-- title:
--   HSm: mul Closed comm
-- statement:
--   The HSm construction uses the mul Closed comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExactFormsLeClosedForms.lean#L176-L178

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

theorem GlobalTheory.CxForm.HolAtlas.HSm.mulClosed_comm {k l : ℕ} (α : A.closedForms k) (β : A.closedForms l) :
    (mulClosed A k l α β : A.Fld) = (-1 : ℂ) ^ (k * l) • (mulClosed A l k β α : A.Fld) := by sorry
