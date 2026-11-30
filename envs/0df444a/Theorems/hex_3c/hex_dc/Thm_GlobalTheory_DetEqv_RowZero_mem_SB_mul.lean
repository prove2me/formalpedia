-- Prove2me | Theorems.hex_3c.hex_dc.Thm_GlobalTheory_DetEqv_RowZero_mem_SB_mul
-- name    : GlobalTheory.DetEqv.RowZero.mem_SB_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:23:51.422932+00:00
-- url     : https://prove2.me/theorems/3cdc3aea-511f-4f4f-b89a-7a3e9fb26622
-- title:
--   Row Zero: mem SB mul
-- statement:
--   The Row Zero construction uses the mem SB mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionalLargeRankVanish.lean#L29-L41

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionalLargeRankVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.RowZero

theorem GlobalTheory.DetEqv.RowZero.mem_SB_mul {Y : Type} [TopologicalSpace Y] {k : Type} [Field k] [TopologicalSpace k]
    [IsTopologicalRing k] {a m : ℕ} (g : GL (Fin m) k) {f : Y × Matrix (Fin a) (Fin m) k → ℂ}
    (hf : f ∈ SB (Y × Matrix (Fin a) (Fin m) k)) :
    (fun p : Y × Matrix (Fin a) (Fin m) k => f (p.1, p.2 * (g : Matrix (Fin m) (Fin m) k))) ∈
      SB (Y × Matrix (Fin a) (Fin m) k) := by sorry
