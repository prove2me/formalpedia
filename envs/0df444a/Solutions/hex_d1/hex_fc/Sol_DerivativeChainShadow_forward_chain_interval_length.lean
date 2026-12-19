-- Prove2me | solution 1 for DerivativeChainShadow.forward_chain_interval_length
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:42:17.170138+00:00
-- url     : https://prove2.me/submissions/0f5a52f1-1952-4424-a5db-06710041d0ae

import Mathlib
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_5a.hex_0f.Thm_DerivativeChainShadow_forward_half_slope_interval_length
set_option autoImplicit false
namespace DerivativeChainShadow
end DerivativeChainShadow

section
set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainShadow

theorem edge_sum_endpoint {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ i : Fin n, (z i.succ - z i.castSucc)) = z (Fin.last n) - z 0 := by
  have h₀ := Fin.sum_univ_succ z
  have h₁ := Fin.sum_univ_castSucc z
  rw [Finset.sum_sub_distrib]
  linear_combination h₁ - h₀

theorem chainCost_edge_sum {n : ℕ} (z : Fin (n + 1) → ℂ) :
    DerivativeChainPrivate.chainCost z =
      ∑ i : Fin n, ‖z i.succ - z i.castSucc‖ := by
  simp only [DerivativeChainPrivate.chainCost]
  rfl

end DerivativeChainShadow

end

section
set_option autoImplicit false
open scoped BigOperators

namespace DerivativeChainShadow

theorem forward_chain_interval_length {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (a b : ℝ)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (ha : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → a ≤ (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re))
    (hb : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) ≤ b)
    (hab : a ≤ b) (hw : b - a < 2) :
    DerivativeChainPrivate.chainCost z ≤
      ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * ‖z (Fin.last n) - z 0‖ := by
  let v : Fin n → ℂ := fun i => e * (z i.succ - z i.castSucc)
  have hδ (i : Fin n) (hv : v i ≠ 0) : z i.succ - z i.castSucc ≠ 0 := by
    intro hz
    apply hv
    simp [v, hz]
  have ha' : ∀ i, v i ≠ 0 → a ≤ (v i).im / (‖v i‖ + (v i).re) := by
    intro i hv
    simpa only [v, norm_mul, he, one_mul] using ha i (hδ i hv)
  have hb' : ∀ i, v i ≠ 0 → (v i).im / (‖v i‖ + (v i).re) ≤ b := by
    intro i hv
    simpa only [v, norm_mul, he, one_mul] using hb i (hδ i hv)
  have h := forward_half_slope_interval_length v a b hf ha' hb' hab hw
  have hc : (∑ i, ‖v i‖) = DerivativeChainPrivate.chainCost z := by
    rw [chainCost_edge_sum]
    simp [v, he]
  have hs : (∑ i, v i) = e * (z (Fin.last n) - z 0) := by
    simp only [v, ← Finset.mul_sum, edge_sum_endpoint]
  simpa only [hc, hs, norm_mul, he, one_mul] using h

end DerivativeChainShadow

end

set_option autoImplicit false
open scoped BigOperators
open DerivativeChainShadow

theorem solution {n : ℕ} (z : Fin (n + 1) → ℂ)
    (e : ℂ) (he : ‖e‖ = 1) (a b : ℝ)
    (hf : ∀ i : Fin n, 0 ≤ (e * (z i.succ - z i.castSucc)).re)
    (ha : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → a ≤ (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re))
    (hb : ∀ i : Fin n, z i.succ - z i.castSucc ≠ 0 → (e * (z i.succ - z i.castSucc)).im /
      (‖z i.succ - z i.castSucc‖ + (e * (z i.succ - z i.castSucc)).re) ≤ b)
    (hab : a ≤ b) (hw : b - a < 2) :
    DerivativeChainPrivate.chainCost z ≤
      ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * ‖z (Fin.last n) - z 0‖ := by
  exact DerivativeChainShadow.forward_chain_interval_length z e he a b hf ha hb hab hw
