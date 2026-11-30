-- Prove2me | Theorems.hex_19.hex_5a.Thm_GlobalTheory_span_inf_span_eq_span_inf_of_rational
-- name    : GlobalTheory.span_inf_span_eq_span_inf_of_rational
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:41:26.606195+00:00
-- url     : https://prove2.me/theorems/195a2825-bf0b-439c-a4f2-803bcdc80abc
-- title:
--   Global Theory: span inf span eq span inf of rational
-- statement:
--   The Global Theory construction uses the span inf span eq span inf of rational property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanInfRationalSubspaceIntegersExt.lean#L6-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpanInfRationalSubspaceIntegersExt.lean#L6-L75

import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentIdealSmulMemSpanRational
import Definitions.hex_54.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanInfRationalSubspaceIntegersExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.span_inf_span_eq_span_inf_of_rational :
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (n : ℕ)
      (M : Submodule (𝓞 K) (Fin n → K)) (W : Submodule K (Fin n → K)),
      Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) '' (M : Set (Fin n → K))) ⊓
        (Submodule.span L ((fun x i => algebraMap K L (x i)) '' (W : Set (Fin n → K)))).restrictScalars (𝓞 L) =
      Submodule.span (𝓞 L) ((fun x i => algebraMap K L (x i)) ''
        ((M ⊓ W.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin n → K)) : Set (Fin n → K))) := by sorry
