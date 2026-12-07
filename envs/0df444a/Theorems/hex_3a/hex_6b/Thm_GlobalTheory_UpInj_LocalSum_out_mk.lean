-- Prove2me | Theorems.hex_3a.hex_6b.Thm_GlobalTheory_UpInj_LocalSum_out_mk
-- name    : GlobalTheory.UpInj.LocalSum.out_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:54.209208+00:00
-- url     : https://prove2.me/theorems/3a6bd1c6-4ac6-5e52-a2a8-11678eb46a35
-- title:
--   Local Sum: out mk
-- statement:
--   The Local Sum construction uses the out mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumLocalEulerFactorHeckeOperators.lean#L32-L38

import Mathlib
import Definitions.hex_f8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivAtOfCfEqOne
import Definitions.hex_f9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumLocalEulerFactorHeckeOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UpInj GlobalTheory.UpInj.LocalSum

theorem GlobalTheory.UpInj.LocalSum.out_mk {Γ : Type} [Group Γ] (K : Subgroup Γ) (c : Γ →* Γ) (δ : Γ) :
    ∃ h, c h ∈ K ∧ Quotient.out (QuotientGroup.mk δ : Γ ⧸ K.comap c) = δ * h := by sorry
