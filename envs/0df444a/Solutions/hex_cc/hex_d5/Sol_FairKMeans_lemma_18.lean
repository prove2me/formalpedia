-- Prove2me | solution 1 for FairKMeans.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:21:42.195679+00:00
-- url     : https://prove2.me/submissions/2b382193-70a4-4c2a-a8e5-9978aa1782df

import Mathlib
import Definitions.hex_00.hex_29.Def_FairKMeans_Model
import Definitions.hex_a2.hex_65.Def_FairKMeans_RelaxedSolution

open FairKMeans

theorem fkm18_bal {d n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → E d) :
    ∑ i, w i • (x i - (∑ j, w j)⁻¹ • ∑ j, w j • x j) = 0 := by
  by_cases hW : ∑ j, w j = 0
  · have h0 : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hw j)).1 hW i (Finset.mem_univ i)
    simp [h0]
  · simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, smul_smul,
      ← Finset.sum_mul, mul_inv_cancel₀ hW, one_smul, sub_self]

theorem fkm18_split {d n : ℕ} (w : Fin n → ℝ) (x : Fin n → E d) (m c : E d)
    (hm : ∑ i, w i • (x i - m) = 0) :
    ∑ i, w i * ‖x i - c‖ ^ 2 = ∑ i, w i * ‖x i - m‖ ^ 2 + (∑ i, w i) * ‖m - c‖ ^ 2 := by
  have key : ∀ i, w i * ‖x i - c‖ ^ 2 =
      w i * ‖x i - m‖ ^ 2 + 2 * inner ℝ (w i • (x i - m)) (m - c) + w i * ‖m - c‖ ^ 2 := by
    intro i
    rw [show x i - c = (x i - m) + (m - c) by abel, norm_add_sq_real, real_inner_smul_left]
    ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hm, inner_zero_left,
    mul_zero, add_zero, Finset.sum_mul]

theorem fkm18_inf {d n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x : Fin n → E d) (m : E d)
    (hm : ∑ i, w i • (x i - m) = 0) :
    (⨅ c : E d, ∑ i, w i * ‖x i - c‖ ^ 2) = ∑ i, w i * ‖x i - m‖ ^ 2 := by
  apply le_antisymm
  · refine (ciInf_le ⟨0, ?_⟩ m).trans_eq rfl
    rintro _ ⟨c, rfl⟩
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by positivity)
  · refine le_ciInf fun c => ?_
    rw [fkm18_split w x m c hm]
    have : 0 ≤ (∑ i, w i) * ‖m - c‖ ^ 2 :=
      mul_nonneg (Finset.sum_nonneg fun i _ => hw i) (by positivity)
    linarith

theorem fkm18_key {d : ℕ} (p π ν m₂ : E d) (l : ℝ) :
    ‖p - π‖ ^ 2 + 2 * l * inner ℝ (ν - p) (π - p) =
      ‖(p - l • (ν - p)) - (π - m₂)‖ ^ 2 - ‖l • (ν - p) - m₂‖ ^ 2
        - 2 * inner ℝ (p - π) m₂ := by
  rw [show (p - l • (ν - p)) - (π - m₂) = (p - π) - (l • (ν - p) - m₂) by abel,
    norm_sub_sq_real (p - π) (l • (ν - p) - m₂), inner_sub_right (p - π) (l • (ν - p)) m₂,
    real_inner_smul_right (p - π) (ν - p) l,
    show π - p = -(p - π) by abel, inner_neg_right, real_inner_comm (p - π) (ν - p)]
  ring

theorem solution {d n m s s' : ℕ} (I : FairKMeans.Instance d n m) (ρ : ℝ) (_hρ : 1 ≤ ρ)
    (φ : Fin n → Fin s → ℝ) (φ' : Fin n → Fin s' → ℝ) (_h : FairKMeans.IsRelaxed I φ)
    (h' : FairKMeans.IsRelaxed I φ') :
    (∀ t : Fin s',
      ∑ p, φ' p t * (‖I.pts p - FairKMeans.cen I φ' t‖ ^ 2
          + 2 * FairKMeans.lam ρ * inner ℝ (FairKMeans.nu I φ p - I.pts p)
            (FairKMeans.cen I φ' t - I.pts p)) =
        (⨅ c : FairKMeans.E d, ∑ p, φ' p t * ‖FairKMeans.plam I ρ φ p - c‖ ^ 2)
          - ⨅ v : FairKMeans.E d, ∑ p, φ' p t * ‖FairKMeans.uvec I ρ φ p - v‖ ^ 2) ∧
      FairKMeans.linCost I ρ φ φ' =
        ∑ t : Fin s', ((⨅ c : FairKMeans.E d, ∑ p, φ' p t * ‖FairKMeans.plam I ρ φ p - c‖ ^ 2)
          - ⨅ v : FairKMeans.E d, ∑ p, φ' p t * ‖FairKMeans.uvec I ρ φ p - v‖ ^ 2) := by
  have hnn : ∀ p t, 0 ≤ φ' p t := h'.1.1
  have part1 : ∀ t : Fin s',
      ∑ p, φ' p t * (‖I.pts p - cen I φ' t‖ ^ 2
          + 2 * lam ρ * inner ℝ (nu I φ p - I.pts p) (cen I φ' t - I.pts p)) =
        (⨅ c : E d, ∑ p, φ' p t * ‖plam I ρ φ p - c‖ ^ 2)
          - ⨅ v : E d, ∑ p, φ' p t * ‖uvec I ρ φ p - v‖ ^ 2 := by
    intro t
    set w : Fin n → ℝ := fun p => φ' p t with hwdef
    have hw : ∀ p, 0 ≤ w p := fun p => hnn p t
    set m₂ : E d := (∑ j, w j)⁻¹ • ∑ j, w j • uvec I ρ φ j
    have h₂ : ∑ p, w p • (uvec I ρ φ p - m₂) = 0 := fkm18_bal w hw _
    have hπ : ∑ p, w p • (I.pts p - cen I φ' t) = 0 := fkm18_bal w hw I.pts
    have h₁ : ∑ p, w p • (plam I ρ φ p - (cen I φ' t - m₂)) = 0 := by
      have : ∀ p, w p • (plam I ρ φ p - (cen I φ' t - m₂)) =
          w p • (I.pts p - cen I φ' t) - w p • (uvec I ρ φ p - m₂) := by
        intro p; rw [← smul_sub]; congr 1; simp only [plam]; abel
      simp only [this, Finset.sum_sub_distrib, hπ, h₂, sub_zero]
    rw [fkm18_inf w hw _ _ h₁, fkm18_inf w hw _ _ h₂, ← Finset.sum_sub_distrib]
    have hz : ∑ p, w p * (-2 * inner ℝ (I.pts p - cen I φ' t) m₂) = 0 := by
      have : ∀ p, w p * (-2 * inner ℝ (I.pts p - cen I φ' t) m₂)
          = -2 * inner ℝ (w p • (I.pts p - cen I φ' t)) m₂ := by
        intro p; rw [real_inner_smul_left]; ring
      simp only [this, ← Finset.mul_sum, ← sum_inner, hπ, inner_zero_left, mul_zero]
    rw [← sub_eq_zero, ← hz, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := fkm18_key (I.pts p) (cen I φ' t) (nu I φ p) m₂ (lam ρ)
    simp only [plam, uvec] at *
    rw [this]; ring
  refine ⟨part1, ?_⟩
  have hnu : ∀ p, nu I φ' p - I.pts p = ∑ t, φ' p t • (cen I φ' t - I.pts p) := by
    intro p
    simp only [nu, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h'.1.2 p, one_smul]
  rw [← Finset.sum_congr rfl fun t _ => part1 t]
  simp only [linCost, CT, hnu, inner_sum, real_inner_smul_right, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring
