-- Prove2me | Theorems.hex_04.hex_44.Thm_GlobalTheory_RightEnd_lineRep_apply
-- name    : GlobalTheory.RightEnd.lineRep_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:43:18.039789+00:00
-- url     : https://prove2.me/theorems/04441494-8d02-5fef-8f7a-d1216a9b5d6c
-- title:
--   Right End: line Rep apply
-- statement:
--   The Right End construction uses the line Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L404-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleRestrictionMirabolicRight.lean#L404-L405

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_51.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjective
import Definitions.hex_4d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleRestrictionMirabolicRight
import Theorems.hex_52.hex_f5.Thm_GlobalTheory_FiniteGL_lineRep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.RightEnd
open Polynomial
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {M : Bool → Type} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
  {c : Bool → Bool → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RightEnd.lineRep_apply (τ : Representation ℂ (GL (M false) k) W) (ψ : GL (M true) k →* ℂˣ)
    (l : Levi k M) (v : W) : lineRep τ ψ l v = (ψ (l true) : ℂ) • τ (l false) v := by sorry
