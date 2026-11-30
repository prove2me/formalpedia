-- Prove2me | solution 1 for GlobalTheory.TupleCone.exists_piece_succ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:47:07.725977+00:00
-- url     : https://prove2.me/submissions/48fc0432-7aad-482b-a028-6c27a648c295

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_f2.hex_35.Thm_GlobalTheory_TupleCone_piece_mul_le
import Theorems.hex_d0.hex_c9.Thm_GlobalTheory_TupleCone_span_pow_le_piece
import Theorems.hex_22.hex_1c.Thm_GlobalTheory_TupleCone_exists_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
variable (o t) [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L] [Finite σ]
namespace GlobalTheory.TupleCone
theorem _root_.solution : ∃ e : ℕ, 0 < e ∧ ∀ d, e ≤ d →
    piece o t (d + 1) = Submodule.span o (Set.range t) * piece o t d := by
  obtain ⟨e, he, N, -, hN, hN', h⟩ := exists_generators o t
  refine ⟨e, he, fun d hd => le_antisymm ((h _).trans (iSup₂_le fun c hc => ?_)) ?_⟩
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
    by_cases hq : e < c.2
    · rw [hN' _ hq, Submodule.mul_bot]
      exact bot_le
    · obtain ⟨m, hm⟩ : ∃ m, c.1 = m + 1 := ⟨c.1 - 1, by omega⟩
      rw [hm, pow_succ', mul_assoc, show d = m + c.2 by omega]
      exact mul_le_mul' le_rfl
        ((mul_le_mul' (span_pow_le_piece m) (hN _)).trans (piece_mul_le _ _))
  · rw [add_comm]
    exact (mul_le_mul' (by simpa using span_pow_le_piece 1) le_rfl).trans
      (piece_mul_le 1 d)
end GlobalTheory.TupleCone
