-- Prove2me | solution 1 for MixedPB.seq_phragmen_overloaded_voters_do_not_pay
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:23:55.373181+00:00
-- url     : https://prove2.me/submissions/46d03b6e-938e-47cc-a648-ca8ec3285a64

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) (t : ℝ) :
    (∀ i, t ≤ ℓ i → phragmenUpdate I ℓ p t i = ℓ i) ∧
    phragmenEarned I ℓ p t = ∑ i ∈ (supporters I p).filter (fun i => ℓ i < t), (t - ℓ i) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold phragmenUpdate
    split_ifs
    · exact max_eq_left hi
    · rfl
  · unfold phragmenEarned
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_right (by linarith)
    · rw [not_lt] at h; exact max_eq_left (by linarith)
