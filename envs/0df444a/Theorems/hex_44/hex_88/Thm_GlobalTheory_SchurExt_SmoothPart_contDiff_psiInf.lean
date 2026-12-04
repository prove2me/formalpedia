-- Prove2me | Theorems.hex_44.hex_88.Thm_GlobalTheory_SchurExt_SmoothPart_contDiff_psiInf
-- name    : GlobalTheory.SchurExt.SmoothPart.contDiff_psiInf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:30:53.570858+00:00
-- url     : https://prove2.me/theorems/44887a7e-61eb-5ba8-a9b4-078cf81176ee
-- title:
--   Smooth Part: cont Diff psi Inf
-- statement:
--   The Smooth Part construction uses the cont Diff psi Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L131-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContDiffOnChartSchurComplementExtension.lean#L131-L140

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_bc.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContDiffOnChartSchurComplementExtension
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
noncomputable section
open GlobalTheory GlobalTheory.SchurExt GlobalTheory.SchurExt.SmoothPart
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.SmoothPart.contDiff_psiInf : ContDiff ℝ ∞ (GlobalTheory.WhitBump.psiInf (E := E)) := by sorry
