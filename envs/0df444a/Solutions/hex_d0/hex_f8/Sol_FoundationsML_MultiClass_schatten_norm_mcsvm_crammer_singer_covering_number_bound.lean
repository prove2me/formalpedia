-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_mcsvm_crammer_singer_covering_number_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:38:40.831517+00:00
-- url     : https://prove2.me/submissions/caf1eae2-ad89-4c71-8432-16809e734a68

import Mathlib
import Theorems.hex_0e.hex_a0.Thm_FoundationsML_MultiClass_schatten_norm_covering_number_data_dependent_bound_measurable
import Theorems.hex_1b.hex_82.Thm_FoundationsML_MultiClass_multiclass_loss_lipschitz_constants_examples

open MeasureTheory Finset Matrix

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 < Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ y : Fin c, (univ.erase y).Nonempty)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => (univ.erase y).sup' (hne y) (fun j => ℓ (t y - t j))
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set ((Fin d → ℝ) → Fin c → ℝ) :=
      {h | ∃ W : Matrix (Fin d) (Fin c) ℝ, sch W ≤ Λ ∧ h = fun x j => ∑ r, W r j * x r}
    let B : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun i => Real.sqrt (∑ r, (S i).1 r ^ 2))
    let R : (Fin n → (Fin d → ℝ) × Fin c) → ℝ := fun S =>
      ⨆ V : Fin n × Fin c → Fin n × Fin c,
        (∑ ε : Fin n × Fin c → Bool,
          ⨆ W : {W : Matrix (Fin d) (Fin c) ℝ // sch W ≤ Λ},
            ∑ a, (if ε a then (1 : ℝ) else -1) * ∑ r, W.1 r (V a).2 * (S (V a).1).1 r) /
          2 ^ (n * c) / (n * c)
    (∀ h ∈ H, ∀ z : (Fin d → ℝ) × Fin c, Ψ z.2 (h z.1) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : (Fin d → ℝ) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → (Fin d → ℝ) × Fin c) × (Fin n → (Fin d → ℝ) × Fin c) =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → (Fin d → ℝ) × Fin c =>
      sSup ((fun h : (Fin d → ℝ) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ h ∈ H,
      Real.sqrt ((1 / n) * ∑ i, Ψ (S i).2 (h (S i).1) ^ 2) ≤
        2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ)) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (2 * Lℓ) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (2 * Lℓ) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (2 * Lℓ) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (2 * Lℓ) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        54 * Lℓ * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by
  intro Ψ sch H B R hb hm hΦ hghost hrad hBpsi hcov hlog δ hδ hδ1
  have hLD := FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples c hc
  have hlipΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤
      (2 * Lℓ) * univ.sup' ⟨⟨0, by omega⟩, mem_univ _⟩ (fun j => |u j - v j|) := by
    intro y u v
    have h := ((hLD y ℓ Lℓ hLℓ.le hanti hlipℓ (hne y)).1.1) u v
    simpa [Ψ] using h
  have hC10 := FoundationsML.MultiClass.schatten_norm_covering_number_data_dependent_bound_measurable
    hn (by omega) D p Λ hp hΛ Ψ (2 * Lℓ) (by positivity) hlipΨ BΨ hBΨ
    hb hm hΦ hghost hrad hBpsi hcov hlog δ hδ hδ1
  refine hC10.trans (le_of_eq ?_)
  congr 2; ext S; simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun h hh => ?_
  rw [show 27 * (2 * Lℓ) = 54 * Lℓ by ring]
