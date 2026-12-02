-- Prove2me | solution 1 for QuadMatIneq.Reduced.theorem_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:26:19.954507+00:00
-- url     : https://prove2.me/submissions/6254cfa9-cd90-478a-be99-5fe5fd36a4ae

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
import Theorems.hex_d6.hex_79.Thm_QuadMatIneq_Reduced_theorem_5_1
import Theorems.hex_06.hex_64.Thm_QuadMatIneq_Reduced_lemma_5_3_a_reduction
import Theorems.hex_ef.hex_e4.Thm_QuadMatIneq_Reduced_gain_5_10_a
import Theorems.hex_7f.hex_1e.Thm_QuadMatIneq_Reduced_lemma_5_3_b_reduction
import Theorems.hex_6a.hex_02.Thm_QuadMatIneq_Reduced_gain_5_10_b
open Matrix QuadMatIneq.Reduced

private lemma gain_cancel {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.PosDef) : K * P * P⁻¹ = K := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

theorem solution {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)
    (hΦ : InPi Φ) (hgen : ∃ As Bs, (As, Bs) ∈ QuadMatIneq.Stabilization.Sigma Φ X Um) :
    -- (a)
    (QuadMatIneq.Stabilization.InformativeQS Φ X Um ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ), P.PosDef ∧ 0 < β ∧
        (lmi59a Φ X Um P β).PosSemidef ∧ (lmi59b Φ X P β).PosSemidef) ∧
    -- Moreover of (a): the gain (5.10) with Γ = P − βI − [I X₊]Φ[I; X₊ᵀ]
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ), P.PosDef → 0 < β →
      (lmi59a Φ X Um P β).PosSemidef → (lmi59b Φ X P β).PosSemidef →
        ∀ AB ∈ QuadMatIneq.Stabilization.Sigma Φ X Um,
          (P - (AB.1 + AB.2 * gain510 Φ X Um (Gamma Φ X P β)) * P *
              (AB.1 + AB.2 * gain510 Φ X Um (Gamma Φ X P β))ᵀ).PosDef ∧
          Filter.Tendsto (fun k : ℕ => (AB.1 + AB.2 * gain510 Φ X Um (Gamma Φ X P β)) ^ k)
            Filter.atTop (nhds 0)) ∧
    -- (b)
    ((-Φ.toBlocks₂₂).PosDef → (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m →
      (QuadMatIneq.Stabilization.InformativeQS Φ X Um ↔
        ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧
          (lmi511a Φ X Um P).PosDef ∧ (lmi511b Φ X P).PosDef)) ∧
    -- Moreover of (b): the gain (5.10) with Γ = P − [I X₊]Φ[I; X₊ᵀ]
    ((-Φ.toBlocks₂₂).PosDef → (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m →
      ∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef →
        (lmi511a Φ X Um P).PosDef → (lmi511b Φ X P).PosDef →
          ∀ AB ∈ QuadMatIneq.Stabilization.Sigma Φ X Um,
            (P - (AB.1 + AB.2 * gain510 Φ X Um (GammaB Φ X P)) * P *
                (AB.1 + AB.2 * gain510 Φ X Um (GammaB Φ X P))ᵀ).PosDef ∧
            Filter.Tendsto (fun k : ℕ => (AB.1 + AB.2 * gain510 Φ X Um (GammaB Φ X P)) ^ k)
              Filter.atTop (nhds 0)) := by
  obtain ⟨hA, hB, hC, hD⟩ := theorem_5_1 Φ X Um hΦ hgen
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA]
    constructor
    · rintro ⟨P, L, β, hP, hβ, hL⟩
      exact ⟨P, β, hP, hβ, (lemma_5_3_a_reduction Φ X Um hΦ P β hP).mp ⟨L, hL⟩⟩
    · rintro ⟨P, β, hP, hβ, ha, hb⟩
      obtain ⟨L, hL⟩ := (lemma_5_3_a_reduction Φ X Um hΦ P β hP).mpr ⟨ha, hb⟩
      exact ⟨P, L, β, hP, hβ, hL⟩
  · intro P β hP hβ ha hb AB hAB
    have h := hC P (gain510 Φ X Um (Gamma Φ X P β) * P) β hP hβ
      (gain_5_10_a Φ X Um hΦ P β hP ha hb) AB hAB
    rwa [gain_cancel _ P hP] at h
  · intro hR hrank
    rw [hB hR hrank]
    constructor
    · rintro ⟨P, L, hP, hL⟩
      exact ⟨P, hP, (lemma_5_3_b_reduction Φ X Um hΦ hR hrank P hP).mp ⟨L, hL⟩⟩
    · rintro ⟨P, hP, ha, hb⟩
      obtain ⟨L, hL⟩ := (lemma_5_3_b_reduction Φ X Um hΦ hR hrank P hP).mpr ⟨ha, hb⟩
      exact ⟨P, L, hP, hL⟩
  · intro hR hrank P hP ha hb AB hAB
    have h := hD P (gain510 Φ X Um (GammaB Φ X P) * P) hP
      (gain_5_10_b Φ X Um hΦ hR hrank P hP ha hb) AB hAB
    rwa [gain_cancel _ P hP] at h
