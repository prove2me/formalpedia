-- Prove2me | Theorems.hex_3c.hex_73.Thm_GlobalTheory_MixedDiscriminant_norm_double_alt_sum_le
-- name    : GlobalTheory.MixedDiscriminant.norm_double_alt_sum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:32.239902+00:00
-- url     : https://prove2.me/theorems/3c7314ce-29d4-4896-9945-1d36225a32a3
-- title:
--   Mixed Discriminant: norm double alt sum le
-- statement:
--   The Mixed Discriminant construction uses the norm double alt sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L118-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantExpansionBound.lean#L118-L156

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}

theorem GlobalTheory.MixedDiscriminant.norm_double_alt_sum_le (n : ℕ) (J : Type) [Fintype J]
    (f : J → Fin n → (Fin n → ℂ) → (Fin n → ℂ) → ℂ) (π : J → Equiv.Perm (Fin n))
    (G : Matrix (Fin n) (Fin n) ℂ) (K : ℝ) (hf : ∀ j k, IsSesq (f j k)) (hG : G.PosSemidef)
    (hK : ∀ x y : Fin n → Fin n → ℂ, ‖∑ j, ∏ k, f j k (x k) (y (π j k))‖ ≤
      K * ∏ k, (gnorm G (x k) * gnorm G (y k))) :
    ‖∑ s : Equiv.Perm (Fin n), ∑ t : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign s * Equiv.Perm.sign t : ℤˣ) : ℤ) : ℂ) *
        ∑ j, ∏ k, f j k (Pi.single (s k) 1) (Pi.single (t (π j k)) 1)‖ ≤
      (n.factorial : ℝ) ^ 2 * K * G.det.re := by sorry
