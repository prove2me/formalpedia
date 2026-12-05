-- Prove2me | Theorems.hex_3f.hex_c3.Thm_GlobalTheory_T_unitary_irreducible_is_admissible
-- name    : GlobalTheory.T.unitary_irreducible_is_admissible
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:30.016616+00:00
-- url     : https://prove2.me/theorems/3fc35cd3-5a3d-5ece-941c-3ba5b6a2a7d5
-- title:
--   T: unitary irreducible is admissible
-- statement:
--   The T construction uses the unitary irreducible is admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIrreducibleIsAdmissibleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryIrreducibleIsAdmissibleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_bf.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIrreducibleIsAdmissible
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_63.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIrreducibleIsAdmissibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitary_irreducible_is_admissible : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsURepOn (UJset ε) π → IsIrredOn (UJset ε) π → GlobalTheory.RealInd.IsIrrAdm ε π := by sorry
