-- Prove2me | solution 1 for IdentifyControl.gadget_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:05:12.499111+00:00
-- url     : https://prove2.me/submissions/b8d603d6-bea7-4912-a337-7cffefbbb10b

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_be.hex_b9.Def_IdentifyControl_SetCoverX
import Theorems.hex_e1.hex_6e.Thm_IdentifyControl_gadget_build
import Theorems.hex_95.hex_9c.Thm_IdentifyControl_gadget_extract

set_option autoImplicit false


namespace IdentifyControl
open SCX

/-- An `α`-approximately minimum identifying set for the gadget yields a set cover of size at most
`α (k/ℓ + m)` for every set cover size `m` (arXiv:2602.16311v1, proof of Theorem 6.2, p. 19:
"`|S'_i| ≤ α (k/ℓ + m*)`"). -/
theorem gadget_approx {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (α : ℝ) (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S)
    (happrox : ∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' → (S.card : ℝ) ≤ α * S'.card)
    (C₀ : Finset (Fin r)) (hC₀ : ∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
      (C.card : ℝ) ≤ α * ((kk n : ℝ) / ll n + C₀.card) := by
  obtain ⟨S', hS', hcard'⟩ := gadget_build fam hcov C₀ hC₀
  obtain ⟨C, hC, hcard⟩ := gadget_extract fam hcov S hS
  refine ⟨C, hC, ?_⟩
  have hl : (0 : ℝ) < ll n := by unfold ll; positivity
  have h1 : (S.card : ℝ) ≤ α * ((kk n : ℝ) + ll n * C₀.card) := by
    have := happrox S' hS'
    rw [hcard'] at this
    push_cast at this
    exact this
  have h2 : (ll n : ℝ) * C.card + kk n ≤ S.card := by exact_mod_cast hcard
  have h3 : (ll n : ℝ) * C.card ≤ α * ((kk n : ℝ) + ll n * C₀.card) := by
    have : (0 : ℝ) ≤ kk n := Nat.cast_nonneg _
    linarith
  have e : α * ((kk n : ℝ) / ll n + C₀.card) = α * ((kk n : ℝ) + ll n * C₀.card) / ll n := by
    field_simp
  rw [e, le_div_iff₀ hl]
  linarith

end IdentifyControl

open IdentifyControl SCX

theorem solution {n r : ℕ} (fam : Fin r → Finset (Fin n)) (hcov : ∀ u : Fin n, ∃ T, u ∈ fam T)
    (α : ℝ) (S : Finset (Arc n r)) (hS : IsIdentifying (Xsc fam) S)
    (happrox : ∀ S' : Finset (Arc n r), IsIdentifying (Xsc fam) S' → (S.card : ℝ) ≤ α * S'.card)
    (C₀ : Finset (Fin r)) (hC₀ : ∀ u : Fin n, ∃ T ∈ C₀, u ∈ fam T) :
    ∃ C : Finset (Fin r), (∀ u : Fin n, ∃ T ∈ C, u ∈ fam T) ∧
      (C.card : ℝ) ≤ α * ((kk n : ℝ) / ll n + C₀.card) :=
  IdentifyControl.gadget_approx fam hcov α S hS happrox C₀ hC₀
