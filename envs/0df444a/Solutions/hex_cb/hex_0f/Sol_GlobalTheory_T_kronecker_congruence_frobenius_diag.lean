-- Prove2me | solution 1 for GlobalTheory.T.kronecker_congruence_frobenius_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:56.843262+00:00
-- url     : https://prove2.me/submissions/99f57cd3-f3e2-4be0-be2b-eff1bbbd3ff6

import Mathlib
import Definitions.hex_64.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceFrobeniusDiag
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_bb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerCongruenceFrobeniusDiagStatement
import Theorems.hex_16.hex_a0.Thm_GlobalTheory_KZ_ES_kron_frob_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (q : ℕ), q.Prime → ∀ (V : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ] Ω), FrobV V q s → ∀ a : X.K, IntC X V a → SmallC X V (X.sl (toGQ !![(q : ℤ), 0; 0, 1]) a - (X.gal s.symm a) ^ q) := by
  first | exact @GlobalTheory.KZ.ES.kron_frob_diag | exact GlobalTheory.KZ.ES.kron_frob_diag | (intros; apply GlobalTheory.KZ.ES.kron_frob_diag <;> assumption)
end _root_.GlobalTheory.T
