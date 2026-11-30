-- Prove2me | Theorems.hex_11.hex_43.Thm_GlobalTheory_Mem_DivModel_span_image_le
-- name    : GlobalTheory.Mem.DivModel.span_image_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:03:06.136215+00:00
-- url     : https://prove2.me/theorems/114324b6-dc0b-4065-a2e9-b31de67f1356
-- title:
--   Div Model: span image le
-- statement:
--   The Div Model construction uses the span image le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L103-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsDivStage.lean#L103-L108

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] {V M ι : Type} [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M]

theorem GlobalTheory.Mem.DivModel.span_image_le [Fintype ι] (σ : K →+* ℂ) (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V) (x : V) :
    e x ∈ Submodule.span ℂ (Set.range (fun a => e (b a))) := by sorry
