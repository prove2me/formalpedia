-- Prove2me | Theorems.hex_1d.hex_f9.Thm_GlobalTheory_SymNorm_apply_mul_inv_apply_eq_zero_of_normalizes
-- name    : GlobalTheory.SymNorm.apply_mul_inv_apply_eq_zero_of_normalizes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:35:52.039049+00:00
-- url     : https://prove2.me/theorems/1df9cf19-8519-42bd-a7f5-1ced52e067c9
-- title:
--   Sym Norm: apply mul inv apply eq zero of normalizes
-- statement:
--   The Sym Norm construction uses the apply mul inv apply eq zero of normalizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L181-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NormaliserUnipSymCharPattern.lean#L181-L188

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_0f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormaliserUnipSymCharPattern
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.SymNorm
variable {k : Type} [Field k] {n : ℕ}

theorem GlobalTheory.SymNorm.apply_mul_inv_apply_eq_zero_of_normalizes {ρ κ : ℕ} (M : GL (Fin n) k) (hM : ∀ h ∈ unipSym k n ρ κ, M * h * M⁻¹ ∈ unipSym k n ρ κ) :
    ∀ p q : Fin n, Prec ρ κ p q → ∀ i j : Fin n, ¬ Prec ρ κ i j →
      (M : Matrix (Fin n) (Fin n) k) i p * ((M⁻¹ : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) q j = 0 := by sorry
