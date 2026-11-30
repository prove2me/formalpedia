-- Prove2me | Theorems.hex_25.hex_4f.Thm_GlobalTheory_ModularLattice_cancel_mem
-- name    : GlobalTheory.ModularLattice.cancel_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:58:26.78328+00:00
-- url     : https://prove2.me/theorems/254f7d13-ab9d-41a3-94d4-b65b56bb5a6c
-- title:
--   Modular Lattice: cancel mem
-- statement:
--   The Modular Lattice construction uses the cancel mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L211-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L211-L218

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

theorem GlobalTheory.ModularLattice.cancel_mem {A b : FractionalIdeal (𝓞 E)⁰ E} (hb : b ≠ 0) {z : E} (h : ∀ t ∈ b, t * z ∈ A * b) : z ∈ A := by sorry
