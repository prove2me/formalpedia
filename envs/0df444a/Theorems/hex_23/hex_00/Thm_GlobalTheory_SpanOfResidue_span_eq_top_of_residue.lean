-- Prove2me | Theorems.hex_23.hex_00.Thm_GlobalTheory_SpanOfResidue_span_eq_top_of_residue
-- name    : GlobalTheory.SpanOfResidue.span_eq_top_of_residue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:33:17.177818+00:00
-- url     : https://prove2.me/theorems/23003359-15be-5312-a709-a3b1d6332ce3
-- title:
--   Span Of Residue: span eq top of residue
-- statement:
--   The Span Of Residue construction uses the span eq top of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmulTopOfEntries.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSmulTopOfEntries.lean#L15-L56

import Mathlib
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmulTopOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SpanOfResidue

theorem GlobalTheory.SpanOfResidue.span_eq_top_of_residue {ι A : Type} [CommRing A] [IsLocalRing A] {r : ℕ}
    (f : ι → Matrix (Fin r) (Fin r) A)
    (h : Submodule.span (IsLocalRing.ResidueField A)
      (Set.range fun (i : ι) ↦ Matrix.map (f i)
        (⇑(IsLocalRing.residue A) : A → IsLocalRing.ResidueField A)) = ⊤) :
    Submodule.span A (Set.range f) = ⊤ := by sorry
