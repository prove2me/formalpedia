-- Prove2me | solution 1 for FoundationsML.MultiClass.variant_lipschitz_schatten_covering_number_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:30:00.009122+00:00
-- url     : https://prove2.me/submissions/9e5cf468-7399-4995-8f90-1e6ec939a882

import Mathlib
import Theorems.hex_0e.hex_a0.Thm_FoundationsML_MultiClass_schatten_norm_covering_number_data_dependent_bound_measurable
import Theorems.hex_be.hex_22.Thm_FoundationsML_MultiClass_variant_l2_lipschitz_implies_linf_lipschitz

open MeasureTheory Finset Matrix

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure ((Fin d → ℝ) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 1 ≤ p) (hΛ : 0 < Λ)
    (Ψ : Fin c → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hL12 : 0 < L1 + L2)
    (hΨ : ∀ y u v, |Ψ y u - Ψ y v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u y - v y|)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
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
        2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2)) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      ∃ C : Finset (Fin n → ℝ), ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε) →
    (∀ (S : Fin n → (Fin d → ℝ) × Fin c), ∀ ε > 4 * (L1 * Real.sqrt c + L2) * R S,
      Real.log (sInf {m | ∃ C : Finset (Fin n → ℝ), C.card = m ∧
        ∀ h ∈ H, ∃ v ∈ C, ∀ i, |Ψ (S i).2 (h (S i).1) - v i| ≤ ε} : ℕ) ≤
        16 * n * c * (L1 * Real.sqrt c + L2) ^ 2 * R S ^ 2 / ε ^ 2 *
          Real.log (2 * Real.exp 1 * (Λ * B S) * n * c * (L1 * Real.sqrt c + L2) / ε)) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → (Fin d → ℝ) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        27 * (L1 * Real.sqrt c + L2) * Λ * B S / Real.sqrt n * (if p ≤ 2 then 1 else (min c d : ℝ) ^ (1 / 2 - 1 / p)) *
          (1 + Real.logb 2 (Real.sqrt 2 * (n : ℝ) ^ (3 / 2 : ℝ) * c) ^ (3 / 2 : ℝ))}).toReal := by
  have hpos : 0 < L1 * Real.sqrt c + L2 := by
    have hc1 : (1 : ℝ) ≤ Real.sqrt c := by
      rw [Real.one_le_sqrt]; exact_mod_cast hc
    nlinarith
  have hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤
      (L1 * Real.sqrt c + L2) * univ.sup' ⟨⟨0, hc⟩, mem_univ _⟩ (fun j => |u j - v j|) :=
    fun y u v => (FoundationsML.MultiClass.variant_l2_lipschitz_implies_linf_lipschitz hc y (Ψ y)
      L1 L2 hL1 hL2 (hΨ y)).2 u v
  exact FoundationsML.MultiClass.schatten_norm_covering_number_data_dependent_bound_measurable
    hn hc D p Λ hp hΛ Ψ (L1 * Real.sqrt c + L2) hpos hlip BΨ hBΨ
