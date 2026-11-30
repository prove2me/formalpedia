-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.hC_wM_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:53.90571+00:00
-- url     : https://prove2.me/submissions/68f7d748-a1d7-438c-951b-8c4d0fb227e6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_54.hex_57.Thm_GlobalTheory_CompanionTheory_Jp_Pos_iD_card_wM
import Theorems.hex_a8.hex_dc.Thm_GlobalTheory_CompanionTheory_Jp_Pos_fourier_nonneg
import Theorems.hex_de.hex_61.Thm_GlobalTheory_CompanionTheory_Jp_Pos_exists_rows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (h : β.rank ≤ a) :
    ∃ x : ℝ, 0 < x ∧ hC ψ₀ β a (wM : GL (Ix n) k) = x := by
  obtain ⟨x, -, ex, hx⟩ := fourier_nonneg ψ₀ β (⊤ : Submodule k (Fin n → k)) ⊥ a
  obtain ⟨c, hc⟩ := exists_rows β a h
  refine ⟨x, hx ⟨c, fun _ => trivial, fun Y hY => hc Y fun i => by simpa using hY i⟩, ?_⟩
  rw [← ex]
  unfold hC
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← iD_card_wM Y, mul_comm a, pow_mul]
  push_cast
  rfl
end GlobalTheory.CompanionTheory.Jp.Pos
