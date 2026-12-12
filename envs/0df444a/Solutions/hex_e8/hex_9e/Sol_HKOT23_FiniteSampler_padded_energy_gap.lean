-- Prove2me | solution 1 for HKOT23.FiniteSampler.padded_energy_gap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:30:29.087712+00:00
-- url     : https://prove2.me/submissions/66ae9ef4-5770-4c4a-8c91-04bdf1b6f38b

import Mathlib
import Theorems.hex_2a.hex_c2.Thm_HKOT23_FiniteSampler_finite_walk_energy_contraction
import Theorems.hex_ad.hex_57.Thm_HKOT23_FiniteSampler_lazy_gate_average_properties

set_option autoImplicit false
set_option linter.all false
open ContinuousLinearMap InnerProductSpace

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Type*} [Fintype J] {n N R : ℕ} (hn : 0 < n) (hN : 0 < N) (hR : 0 < R)
    (emb : Fin n × J ↪ Fin N) (V : Fin N → E →ₗᵢ[ℂ] E) (τ : Equiv.Perm (Fin N))
    (hInv : ∀ j x y, inner ℂ (V j x) y = inner ℂ x (V (τ j) y))
    (idle : ∀ j, j ∉ Set.range emb → ∀ x, V j x = x)
    (hHalf : 2*Fintype.card (Fin n × J) ≤ N)
    (Q : Fin n → E →L[ℂ] E) (P : E →L[ℂ] E)
    (hP : P.IsSymmetric) (hPP : P*P=P) (hcomp : ‖1-P‖ ≤ 1)
    (hQ : ∀ i, (Q i).IsSymmetric) (hQQ : ∀ i, Q i*Q i=Q i)
    (hgap : ‖((n:ℂ)⁻¹ • (∑ i, Q i))-P‖ ≤ 1-1/((n:ℝ)*(9*2^45)))
    (hLocal : ∀ i x, ‖x-Q i x‖^2 ≤ 4*(R:ℝ)^2*∑ j : J, ‖V (emb (i,j)) x-x‖^2) :
    let T := (N:ℂ)⁻¹ • ∑ j, (V j).toContinuousLinearMap
    T*P=P → P*T=P → ‖T-P‖ ≤ 1-(8*(N:ℝ)*R^2*(9*2^45))⁻¹ := by
  intro T hp ph
  obtain ⟨hs,hl,he⟩ := HKOT23.FiniteSampler.lazy_gate_average_properties N hN emb V τ hInv idle hHalf
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  apply HKOT23.FiniteSampler.finite_walk_energy_contraction hn hN Q P V T rfl hs hP hp ph hPP
    hcomp hQ hQQ (1/((n:ℝ)*(9*2^45))) (4*(R:ℝ)^2) _ (by positivity) (by positivity) ?_ ?_ hgap hl
  · intro x _
    rw [← he,Fintype.sum_prod_type,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hLocal i x
  · apply inv_le_one_of_one_le₀
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hN') (one_le_pow₀ hR')) (by norm_num)
  · apply le_of_eq
    field_simp
    <;> ring
