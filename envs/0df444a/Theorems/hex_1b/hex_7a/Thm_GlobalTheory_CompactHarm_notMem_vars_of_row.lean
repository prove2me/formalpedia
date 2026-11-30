-- Prove2me | Theorems.hex_1b.hex_7a.Thm_GlobalTheory_CompactHarm_notMem_vars_of_row
-- name    : GlobalTheory.CompactHarm.notMem_vars_of_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:40:19.601692+00:00
-- url     : https://prove2.me/theorems/1b7a6b97-08ad-4228-9412-97d7d3281a84
-- title:
--   Compact Harm: not Mem vars of row
-- statement:
--   The Compact Harm construction uses the not Mem vars of row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueJointTop.lean#L35-L41

import Mathlib
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
open GlobalTheory GlobalTheory.CompactHarm
variable {σ τ : Type} {k l m p q : ℕ}

theorem GlobalTheory.CompactHarm.notMem_vars_of_row (z : Fin k × Fin m → σ) {P : MvPolynomial σ ℂ} {c : Fin k}
    (h : rowOp ℂ z c c P = (0 : ℂ) • P) (i : Fin m) : z (c, i) ∉ P.vars := by sorry
