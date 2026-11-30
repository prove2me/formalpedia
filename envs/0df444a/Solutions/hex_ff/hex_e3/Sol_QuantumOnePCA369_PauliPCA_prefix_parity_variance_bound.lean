-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.prefix_parity_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:02:54.92717+00:00
-- url     : https://prove2.me/submissions/d814e6f5-3920-4e41-8496-97f010217d2d

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_06.hex_c0.Thm_QuantumOnePCA369_PauliPCA_prefix_born_marginal
import Theorems.hex_aa.hex_b2.Thm_QuantumOnePCA369_PauliPCA_prefix_parity_first_moment
import Theorems.hex_a0.hex_2f.Thm_QuantumOnePCA369_PauliPCA_pauli_born_distribution
open Matrix
namespace QuantumOnePCA369.PauliPCA.VMaux
open QuantumOnePCA369.PauliPCA
lemma sgn_re_sq (c : ZMod 2) : (sgn c).re ^ 2 = 1 := by
  unfold sgn
  rcases neg_one_pow_eq_or ℂ c.val with h | h <;> rw [h] <;> simp
theorem variance_bound {n ℓ m : ℕ} (hn : ℓ + m = n) (x z : Bits n)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ) (hρ : IsDensity ρ)
    (hxz : ∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) :
    ∑ y : Bits n, bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X
        else PauliBasis.Y) y *
      ((if prefixBits ℓ y = s then (1 : ℝ) else 0) *
          (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re -
        (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) *
          pauli x z))).re) ^ 2 ≤ prefixMass ℓ m ρ s := by
  set θ : PauliSetting n := fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X
    else PauliBasis.Y with hθ
  set p : Bits n → ℝ := fun y => bornProb ρ θ y with hp
  set ind : Bits n → ℝ := fun y => if prefixBits ℓ y = s then (1 : ℝ) else 0 with hind
  set f : Bits n → ℝ := fun y => ind y *
    (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re with hf
  set M := (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) *
    pauli x z))).re with hM
  have hℓ : ℓ ≤ n := by omega
  obtain ⟨-, -, hsum, hnn⟩ := pauli_born_distribution θ ρ
  have hp1 : ∑ y, p y = 1 := by
    simp only [hp]; rw [hsum, hρ.2]; simp
  have hp0 : ∀ y, 0 ≤ p y := fun y => hnn hρ.1 y
  have hmean : ∑ y, p y * f y = M := by
    have := prefix_parity_first_moment hℓ x z ρ s hxz
    rw [hM, ← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hp, hf, hind, hθ]; ring
  have hθZ : ∀ j : Fin n, j.val < ℓ → θ j = PauliBasis.Z := by
    intro j hj; simp [hθ, (hxz j hj).1]
  have hmarg : ∑ y, p y * ind y = prefixMass ℓ m ρ s := by
    have := prefix_born_marginal hn θ ρ s hθZ
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hp, hind]; ring
  have hf2 : ∀ y, f y ^ 2 = ind y := by
    intro y
    simp only [hf, hind, mul_pow, sgn_re_sq, mul_one]
    split_ifs <;> norm_num
  have hexp : ∑ y, p y * (f y - M) ^ 2 = ∑ y, p y * f y ^ 2 - M ^ 2 := by
    have : ∀ y, p y * (f y - M) ^ 2 = p y * f y ^ 2 - 2 * M * (p y * f y) + M ^ 2 * p y := by
      intro y; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmean, hp1]
    ring
  show ∑ y, p y * (f y - M) ^ 2 ≤ prefixMass ℓ m ρ s
  rw [hexp, ← hmarg]
  simp_rw [hf2]
  nlinarith [sq_nonneg M]
end QuantumOnePCA369.PauliPCA.VMaux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {n ℓ m : ℕ}, ℓ + m = n → ∀ (x z : Bits n) (ρ : Matrix (Bits n) (Bits n) ℂ) (s : Bits ℓ), IsDensity ρ → (∀ j : Fin n, j.val < ℓ → x j = 0 ∧ z j = 0) → ∑ y : Bits n, bornProb ρ (fun j => if x j = 0 then PauliBasis.Z else if z j = 0 then PauliBasis.X else PauliBasis.Y) y * ((if prefixBits ℓ y = s then (1 : ℝ) else 0) * (sgn (∑ j ∈ Finset.univ.filter (fun j => x j ≠ 0 ∨ z j ≠ 0), y j)).re - (Matrix.trace (ρ * (Matrix.diagonal (fun a : Bits n => if prefixBits ℓ a = s then (1 : ℂ) else 0) * pauli x z))).re) ^ 2 ≤ prefixMass ℓ m ρ s := by
  intro n ℓ m hn x z ρ s hρ hxz
  exact QuantumOnePCA369.PauliPCA.VMaux.variance_bound hn x z ρ s hρ hxz
