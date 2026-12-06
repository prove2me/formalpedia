-- Prove2me | Theorems.hex_11.hex_86.Thm_GlobalTheory_DetEqv_BlockForm_mul_apply_castAdd
-- name    : GlobalTheory.DetEqv.BlockForm.mul_apply_castAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:58:39.377206+00:00
-- url     : https://prove2.me/theorems/11868eaa-e0aa-5c02-9b5b-02ebe97e644e
-- title:
--   Block Form: mul apply cast Add
-- statement:
--   The Block Form construction uses the mul apply cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitWeilEquivariantFunctionalBlock.lean#L41-L46

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
omit [TopologicalSpace k]

theorem GlobalTheory.DetEqv.BlockForm.mul_apply_castAdd {n x m : ℕ} (X : Matrix (Fin n) (Fin (x + m)) k) (M : Matrix (Fin (x + m)) (Fin (x + m)) k)
    (i : Fin n) (j : Fin x) (h1 : ∀ l : Fin m, M (Fin.natAdd x l) (Fin.castAdd m j) = 0)
    (h0 : ∀ l : Fin x, M (Fin.castAdd m l) (Fin.castAdd m j) = (1 : Matrix (Fin x) (Fin x) k) l j) :
    (X * M) i (Fin.castAdd m j) = X i (Fin.castAdd m j) := by sorry
