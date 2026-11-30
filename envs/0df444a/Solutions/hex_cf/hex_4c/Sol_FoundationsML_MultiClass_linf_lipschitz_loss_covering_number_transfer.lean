-- Prove2me | solution 1 for FoundationsML.MultiClass.linf_lipschitz_loss_covering_number_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:29.149132+00:00
-- url     : https://prove2.me/submissions/cd4caeb9-e837-4a90-8c8d-cc4db6c6e179

import Mathlib

open Finset

theorem solution {n c : ℕ} (Ψ : Fin n → (Fin c → ℝ) → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hΨ : ∀ i (s s' : Fin c → ℝ), |Ψ i s - Ψ i s'| ≤ L * ‖s - s'‖)
    (A : Set (Fin n → Fin c → ℝ)) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∃ C : Finset (Fin n → Fin c → ℝ), ∀ a ∈ A, ∃ r ∈ C, ∀ i k, |a i k - r i k| ≤ ε) :
    sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ b ∈ (fun a : Fin n → Fin c → ℝ => fun i => Ψ i (a i)) '' A, ∃ u ∈ C, ∀ i, |b i - u i| ≤ L * ε} ≤
      sInf {m | ∃ C : Finset (Fin n → Fin c → ℝ), C.card = m ∧
        ∀ a ∈ A, ∃ r ∈ C, ∀ i k, |a i k - r i k| ≤ ε} := by
  classical
  obtain ⟨C0, hC0⟩ := hA
  obtain ⟨C, hCc, hCcov⟩ := Nat.sInf_mem (s := {m | ∃ C : Finset (Fin n → Fin c → ℝ), C.card = m ∧
        ∀ a ∈ A, ∃ r ∈ C, ∀ i k, |a i k - r i k| ≤ ε}) ⟨_, C0, rfl, hC0⟩
  rw [← hCc]
  refine le_trans (Nat.sInf_le ⟨C.image (fun r : Fin n → Fin c → ℝ => fun i => Ψ i (r i)), rfl, ?_⟩)
    card_image_le
  rintro b ⟨a, ha, rfl⟩
  obtain ⟨r, hr, hri⟩ := hCcov a ha
  refine ⟨fun i => Ψ i (r i), mem_image_of_mem _ hr, fun i => ?_⟩
  have hn : ‖a i - r i‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).2 fun k => by
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact hri i k
  exact (hΨ i (a i) (r i)).trans (mul_le_mul_of_nonneg_left hn hL)
