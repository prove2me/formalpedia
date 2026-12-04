-- Prove2me | Theorems.hex_06.hex_95.Thm_GlobalTheory_DivTransfer_entry_mem
-- name    : GlobalTheory.DivTransfer.entry_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:37:34.517851+00:00
-- url     : https://prove2.me/theorems/069586c0-d8bc-5a06-bbbc-6d4aeb6ee9bd
-- title:
--   Div Transfer: entry mem
-- statement:
--   The Div Transfer construction uses the entry mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L45-L48

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_fd.hex_d6.Thm_GlobalTheory_DualDivU_entry_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}

theorem GlobalTheory.DivTransfer.entry_mem {a : GL (Fin n) K} (ha : a ∈ GLint (Fin n) O) (i j : Fin n) :
    (a : Matrix (Fin n) (Fin n) K) i j ∈ O := by sorry
