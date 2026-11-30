-- Prove2me | solution 1 for GlobalTheory.T.determinant_expansion_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:22:24.318677+00:00
-- url     : https://prove2.me/submissions/0a8f8586-28e8-42f3-971f-96cff28675d7

import Mathlib
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_93.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBoundStatement
import Theorems.hex_3c.hex_73.Thm_GlobalTheory_MixedDiscriminant_norm_double_alt_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (J : Type) [Fintype J] (f : J → Fin n → (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (π : J → Equiv.Perm (Fin n)) (G : Matrix (Fin n) (Fin n) ℂ) (K : ℝ), (∀ j k, GlobalTheory.HermFrame.IsSesq (f j k)) → G.PosSemidef → (∀ x y : Fin n → Fin n → ℂ, ‖∑ j, ∏ k, f j k (x k) (y (π j k))‖ ≤ K * ∏ k, (GlobalTheory.HermFrame.gnorm G (x k) * GlobalTheory.HermFrame.gnorm G (y k))) → ‖∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n), (((Equiv.Perm.sign s * Equiv.Perm.sign t : ℤˣ) : ℤ) : ℂ) * ∑ j, ∏ k, f j k (Pi.single (s k) 1) (Pi.single (t (π j k)) 1)‖ ≤ (n.factorial : ℝ) ^ 2 * K * G.det.re := by
  first | exact @GlobalTheory.MixedDiscriminant.norm_double_alt_sum_le | exact GlobalTheory.MixedDiscriminant.norm_double_alt_sum_le | (intros; apply GlobalTheory.MixedDiscriminant.norm_double_alt_sum_le <;> assumption)
end _root_.GlobalTheory.T
