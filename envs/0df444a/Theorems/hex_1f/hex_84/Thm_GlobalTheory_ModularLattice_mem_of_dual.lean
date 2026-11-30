-- Prove2me | Theorems.hex_1f.hex_84.Thm_GlobalTheory_ModularLattice_mem_of_dual
-- name    : GlobalTheory.ModularLattice.mem_of_dual
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:58:20.406741+00:00
-- url     : https://prove2.me/theorems/1f843757-6d4d-407d-9cbf-8426d99e1655
-- title:
--   Modular Lattice: mem of dual
-- statement:
--   The Modular Lattice construction uses the mem of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L238-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L238-L249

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

theorem GlobalTheory.ModularLattice.mem_of_dual {h : (Fin d → E) → (Fin d → E) → E} (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x)
    {A b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) {L : Submodule (𝓞 E) (Fin d → E)}
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, h y x ∈ A) (N : Submodule (𝓞 E) (Fin d → E))
    (hN : ∀ t ∈ b, ∀ y ∈ L, t • y ∈ N) {x : Fin d → E} (hx : ∀ y ∈ L, h y x ∈ A * b) : x ∈ N := by sorry
