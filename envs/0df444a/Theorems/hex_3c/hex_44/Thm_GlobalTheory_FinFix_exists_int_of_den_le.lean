-- Prove2me | Theorems.hex_3c.hex_44.Thm_GlobalTheory_FinFix_exists_int_of_den_le
-- name    : GlobalTheory.FinFix.exists_int_of_den_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:30:13.82318+00:00
-- url     : https://prove2.me/theorems/3c44e4b8-c498-5113-94c9-11f2ad5bcc84
-- title:
--   Fin Fix: exists int of den le
-- statement:
--   The Fin Fix construction uses the exists int of den le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntOfDenLe.lean#L18-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntOfDenLe.lean#L18-L35

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedImageInFinitelyGeneratedSubgroupStatement
import Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingsRealIndependent
import Definitions.hex_55.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorSquaredBound
import Definitions.hex_6d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominatorsStatement
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicDenominatorBound
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.FinFix
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FinFix.exists_int_of_den_le (D k : ℕ) (hD : 0 < D) (q : ℚ)
    (h1 : ∀ ℓ : ℕ, ℓ ≠ p → q.den.factorization ℓ ≤ D.factorization ℓ) (h2 : q.den.factorization p ≤ k) :
    ∃ m : ℤ, ((D * p ^ k : ℕ) : ℚ) * q = m := by sorry
