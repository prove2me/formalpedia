-- Prove2me | Theorems.hex_1a.hex_db.Thm_GlobalTheory_SemisimpleDecomp_exists_decomp
-- name    : GlobalTheory.SemisimpleDecomp.exists_decomp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:00.376352+00:00
-- url     : https://prove2.me/theorems/1adbed3a-cf4c-51b1-8a60-c08274f08fa6
-- title:
--   Semisimple Decomp: exists decomp
-- statement:
--   The Semisimple Decomp construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L36-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SemisimpleMatrixRepIsInternalIrreducible.lean#L36-L79

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.SemisimpleDecomp
variable {k Γ : Type} [Field k] [Group Γ] {a : ℕ}

theorem GlobalTheory.SemisimpleDecomp.exists_decomp {ρ : Γ →* GL (Fin a) k} (hρ : IsSSRep ρ) (U : Submodule k (Fin a → k))
    (hU : IsInv ρ U) : ∃ (n : ℕ) (Vs : Fin n → Submodule k (Fin a → k)),
      iSupIndep Vs ∧ iSup Vs = U ∧ ∀ j, IsIrrSub ρ (Vs j) := by sorry
