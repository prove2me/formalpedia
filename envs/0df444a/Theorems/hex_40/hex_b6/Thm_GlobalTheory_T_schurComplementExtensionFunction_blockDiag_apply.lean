-- Prove2me | Theorems.hex_40.hex_b6.Thm_GlobalTheory_T_schurComplementExtensionFunction_blockDiag_apply
-- name    : GlobalTheory.T.schurComplementExtensionFunction_blockDiag_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:27.208248+00:00
-- url     : https://prove2.me/theorems/40b62efe-7af6-5db8-ac30-d6d60bd83753
-- title:
--   T: schur Complement Extension Function block Diag apply
-- statement:
--   The T construction uses the schur Complement Extension Function block Diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementExtensionFunctionBlockDiagApplyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchurComplementExtensionFunctionBlockDiagApplyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ee.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApply
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_12.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurComplementExtensionFunctionBlockDiagApplyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schurComplementExtensionFunction_blockDiag_apply : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m r : ℕ) (β : GA E (m + 1) → ℂ) (b₁ : GA E (r + 1) → ℂ) (χ : (Fin (r + 1) → Fin (m + 1) → Cinf E) → ℝ), ∀ h : GA E (m + 1), schurF β b₁ χ (GroundTheory.Automorphic.FourierWhittaker.blockGL (by omega : m + 1 ≤ m + r + 1 + 1) h) = β h * b₁ 1 * (χ 0 : ℂ) := by sorry
