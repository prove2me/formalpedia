-- Prove2me | Theorems.hex_0f.hex_5d.Thm_GlobalTheory_JSW_Cut_cell_finite_disjoint_union
-- name    : GlobalTheory.JSW.Cut.cell_finite_disjoint_union
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:14.170583+00:00
-- url     : https://prove2.me/theorems/0f5d982b-e13d-5a13-b73a-65b0fb718b53
-- title:
--   Cut: cell finite disjoint union
-- statement:
--   The Cut construction uses the cell finite disjoint union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L33-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentDoubleCosetCellFiniteDisjointIUnion.lean#L33-L93

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_34.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open Pointwise
variable {F : Type} [NormedField F] {n : ℕ}

theorem GlobalTheory.JSW.Cut.cell_finite_disjoint_union (B B' : Subgroup (GL (Fin n) F)) (hB : IsCompact (B : Set (GL (Fin n) F)))
    (hB' : IsOpen (B' : Set (GL (Fin n) F))) (hle : B' ≤ B) (h₀ : GL (Fin n) F) :
    ∃ s : Finset (GL (Fin n) F), (∀ x ∈ s, x ∈ cell h₀ (B : Set (GL (Fin n) F))) ∧
      cell h₀ (B : Set (GL (Fin n) F)) = (⋃ x ∈ s, cell x (B' : Set (GL (Fin n) F))) ∧
      (s : Set (GL (Fin n) F)).PairwiseDisjoint fun x => cell x (B' : Set (GL (Fin n) F)) := by sorry
