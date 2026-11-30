-- Prove2me | Theorems.hex_3f.hex_bb.Thm_GlobalTheory_SymSqForm_refl_mem
-- name    : GlobalTheory.SymSqForm.refl_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:30:03.347069+00:00
-- url     : https://prove2.me/theorems/3fbbaecd-e965-498b-b940-67b3a23232e7
-- title:
--   Sym Sq Form: refl mem
-- statement:
--   The Sym Sq Form construction uses the refl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L102-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryInvariantHermitianFormSymmEqSmulTrace.lean#L102-L111

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
variable {f : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ → ℂ}

theorem GlobalTheory.SymSqForm.refl_mem (u : Fin n → ℂ) (c : ℂ) (hu : star u = u) (hc : star c = c)
    (h : c * (c * (u ⬝ᵥ u)) = 2 * c) :
    (1 - c • vecMulVec u u) ∈ Matrix.unitaryGroup (Fin n) ℂ := by sorry
