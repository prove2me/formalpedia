-- Prove2me | Theorems.hex_22.hex_90.Thm_GlobalTheory_SmGL_SegModel_prod_ne_det
-- name    : GlobalTheory.SmGL.SegModel.prod_ne_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:59:23.584418+00:00
-- url     : https://prove2.me/theorems/2290e76b-c808-53bc-b1cf-7187cc085b1c
-- title:
--   Seg Model: prod ne det
-- statement:
--   The Seg Model construction uses the prod ne det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/SubsingletonIrrClZero.lean#L39-L63

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.SegModel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.SmGL.SegModel.prod_ne_det (h : Published.ZelevinskyPolynomialRing) {χ ψ ω : kˣ →* ℂˣ} (hχ : IsSmoothChar χ)
    (hψ : IsSmoothChar ψ) (hω : IsSmoothChar ω) :
    IsEmpty ((prod₂ (detRep (Fin 1) χ) (detRep (Fin 1) ψ)).Equiv
      (detRep (Fin 2) (ω * absPow k ((((2 : ℕ) : ℂ) - 1) / 2)))) := by sorry
