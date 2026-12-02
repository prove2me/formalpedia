-- Prove2me | solution 1 for QuadMatIneq.Reduced.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:09:47.28718+00:00
-- url     : https://prove2.me/submissions/1ac02cd6-a6a8-4e22-b0a7-e2e1252ce586

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
import Theorems.hex_b8.hex_a5.Thm_QuadMatIneq_Stabilization_theorem_5_1
open Matrix

theorem solution {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ)
    (hΦ : QuadMatIneq.Reduced.InPi Φ)
    (hgen : ∃ As Bs, (As, Bs) ∈ QuadMatIneq.Stabilization.Sigma Φ X Um) :
    (QuadMatIneq.Stabilization.InformativeQS Φ X Um ↔
      ∃ (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) (β : ℝ),
        P.PosDef ∧ 0 < β ∧ (QuadMatIneq.Reduced.lmi55 Φ X Um P L β).PosSemidef) ∧
    ((-Φ.toBlocks₂₂).PosDef → (Matrix.fromRows (QuadMatIneq.Stabilization.Xminus X) Um).rank = n + m →
      (QuadMatIneq.Stabilization.InformativeQS Φ X Um ↔
        ∃ (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
          P.PosDef ∧ (QuadMatIneq.Stabilization.lmi56 Φ X Um P L).PosDef)) ∧
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ) (β : ℝ),
      P.PosDef → 0 < β → (QuadMatIneq.Reduced.lmi55 Φ X Um P L β).PosSemidef →
        ∀ AB ∈ QuadMatIneq.Stabilization.Sigma Φ X Um,
          (P - (AB.1 + AB.2 * (L * P⁻¹)) * P * (AB.1 + AB.2 * (L * P⁻¹))ᵀ).PosDef ∧
          Filter.Tendsto (fun k : ℕ => (AB.1 + AB.2 * (L * P⁻¹)) ^ k) Filter.atTop (nhds 0)) ∧
    (∀ (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
      P.PosDef → (QuadMatIneq.Stabilization.lmi56 Φ X Um P L).PosDef →
        ∀ AB ∈ QuadMatIneq.Stabilization.Sigma Φ X Um,
          (P - (AB.1 + AB.2 * (L * P⁻¹)) * P * (AB.1 + AB.2 * (L * P⁻¹))ᵀ).PosDef ∧
          Filter.Tendsto (fun k : ℕ => (AB.1 + AB.2 * (L * P⁻¹)) ^ k) Filter.atTop (nhds 0)) := by
  obtain ⟨hA, hB, hC, hD⟩ := QuadMatIneq.Stabilization.theorem_5_1 Φ X Um hΦ hgen
  exact ⟨hA, hB, fun P L β hP hβ h => hC P L β hP hβ h, fun P L hP h => hD P L hP h⟩
