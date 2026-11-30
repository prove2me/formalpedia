-- Prove2me | Theorems.hex_3c.hex_07.Thm_GlobalTheory_span_matrix_eq_top_of_residue_span
-- name    : GlobalTheory.span_matrix_eq_top_of_residue_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:38:39.874408+00:00
-- url     : https://prove2.me/theorems/3c074ac8-a586-59ab-bc2e-fdb42288f0e3
-- title:
--   Global Theory: span matrix eq top of residue span
-- statement:
--   The Global Theory construction uses the span matrix eq top of residue span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRepMatrixEqTopOfResidueSpanEqTop.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpanRepMatrixEqTopOfResidueSpanEqTop.lean#L9-L20

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_5c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSmulTopOfEntries
import Definitions.hex_cc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfResidueSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
open GlobalTheory

theorem GlobalTheory.span_matrix_eq_top_of_residue_span {ι A : Type} [CommRing A] [IsLocalRing A] {r : ℕ}
    (f : ι → Matrix (Fin r) (Fin r) A)
    (h : Submodule.span (IsLocalRing.ResidueField A)
      (Set.range (fun i => (f i).map (IsLocalRing.residue A))) = ⊤) :
    Submodule.span A (Set.range f) = ⊤ := by sorry
