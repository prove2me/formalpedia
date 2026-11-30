-- Prove2me | Theorems.hex_1b.hex_5d.Thm_GlobalTheory_ModularLattice_span_eq_top_of_smul
-- name    : GlobalTheory.ModularLattice.span_eq_top_of_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:17.471016+00:00
-- url     : https://prove2.me/theorems/1b5ddf4f-bc8d-46ce-b9f4-f32602e3eddf
-- title:
--   Modular Lattice: span eq top of smul
-- statement:
--   The Modular Lattice construction uses the span eq top of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L251-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L251-L257

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}

theorem GlobalTheory.ModularLattice.span_eq_top_of_smul {L M : Submodule (𝓞 E) (Fin d → E)} (hL : Submodule.span E (L : Set (Fin d → E)) = ⊤)
    {t : E} (ht : t ≠ 0) (hM : ∀ y ∈ L, t • y ∈ M) : Submodule.span E (M : Set (Fin d → E)) = ⊤ := by sorry
