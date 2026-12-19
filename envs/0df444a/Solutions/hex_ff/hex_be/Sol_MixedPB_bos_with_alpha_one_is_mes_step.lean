-- Prove2me | solution 1 for MixedPB.bos_with_alpha_one_is_mes_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:20:54.621813+00:00
-- url     : https://prove2.me/submissions/9d309bcf-473b-4454-bcfa-30b51635dbc0

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (S : Finset P) (b : Fin n → ℝ) (p : P) (ρ : ℝ) :
    (BOSAffordable I b p 1 ρ ↔ MESRate I I.cost ⟨S, b⟩ p ρ) ∧
    bosUpdate I b p ρ = (mesNext I I.cost ⟨S, b⟩ p ρ).remaining ∧
    insert p S = (mesNext I I.cost ⟨S, b⟩ p ρ).chosen := by
  refine ⟨?_, ?_, rfl⟩
  · unfold BOSAffordable MESRate
    simp only [one_mul]
    constructor
    · rintro ⟨-, -, hρ, h⟩; exact ⟨hρ, h.symm⟩
    · rintro ⟨hρ, h⟩; exact ⟨one_pos, le_rfl, hρ, h.symm⟩
  · funext i
    unfold bosUpdate mesNext
    simp only
    split_ifs
    · rcases le_total (b i) (ρ * I.cost p) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
    · rfl
