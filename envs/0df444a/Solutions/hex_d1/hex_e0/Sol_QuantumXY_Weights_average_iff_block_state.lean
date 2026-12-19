-- Prove2me | solution 1 for QuantumXY.Weights.average_iff_block_state
-- status  : ACCEPTED   (prove)
-- author  : @alingalatan
-- created : 2026-12-18T19:40:13.067634+00:00
-- url     : https://prove2.me/submissions/3357e195-0d2f-400b-9217-824e7dfae41b

import Definitions.hex_d7.hex_b1.Def_QuantumXYModel
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

open QuantumXY QuantumXY.Qubit QuantumXY.Weights

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (W : Weights V) :
    (∃ f : (V → Grid.Letter V) → Dyadic.Word 24 → State V,
       (∀ x w, ‖f x w‖ = 1 ∧ BlockProduct (f x w)) ∧
       ∀ ψ : State V, ‖ψ‖ = 1 →
         (745:ℝ)/1000 * W.energy ψ ≤
           (∑ x, ∑ w, W.energy (f x w)) / (2:ℝ)^(Fintype.card V * Grid.depth V + 24)) ↔
    (∃ φ : State V, ‖φ‖ = 1 ∧ BlockProduct φ ∧
       ∀ ψ : State V, ‖ψ‖ = 1 → (745:ℝ)/1000 * W.energy ψ ≤ W.energy φ) := by
  have random_bits : Fintype.card ((V → Grid.Letter V) × Dyadic.Word 24) =
      2^(Fintype.card V * Grid.depth V + 24) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      ← pow_mul,mul_comm (Grid.depth V),pow_add]
  constructor
  · rintro ⟨f, hf, he⟩
    let Ω := (V → Grid.Letter V) × Dyadic.Word 24
    let E := fun ω : Ω => W.energy (f ω.1 ω.2)
    obtain ⟨a, _, best⟩ := Finset.exists_max_image (Finset.univ : Finset Ω) E
      Finset.univ_nonempty
    refine ⟨f a.1 a.2, (hf a.1 a.2).1, (hf a.1 a.2).2, ?_⟩
    intro ψ hψ
    refine (he ψ hψ).trans ?_
    have h : (∑ ω : Ω, E ω) ≤ ∑ _ω : Ω, E a :=
      Finset.sum_le_sum best
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card Ω = 2^(Fintype.card V * Grid.depth V + 24) from
      random_bits,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [div_le_iff₀ (by positivity), mul_comm]
    rw [Fintype.sum_prod_type] at h
    exact h
  · rintro ⟨φ, hφ, hblock, bound⟩
    refine ⟨fun _ _ => φ, fun _ _ => ⟨hφ, hblock⟩, ?_⟩
    intro ψ hψ
    let Ω := (V → Grid.Letter V) × Dyadic.Word 24
    have h : (∑ _ω : Ω, W.energy φ) =
        (2:ℝ)^(Fintype.card V * Grid.depth V + 24) * W.energy φ := by
      rw [Finset.sum_const,Finset.card_univ,show Fintype.card Ω =
        2^(Fintype.card V * Grid.depth V + 24) from random_bits,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Fintype.sum_prod_type] at h
    rw [h, mul_div_cancel_left₀ _ (by positivity)]
    exact bound ψ hψ
