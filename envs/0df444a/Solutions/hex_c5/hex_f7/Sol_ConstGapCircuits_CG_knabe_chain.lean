-- Prove2me | solution 1 for ConstGapCircuits.CG.knabe_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:28:39.701122+00:00
-- url     : https://prove2.me/submissions/5b4a3bb6-e424-4585-a3f9-35baa3b9855a

import Mathlib
import Definitions.hex_d7.hex_3f.Def_ConstGapCircuits_walks
open scoped ComplexOrder

namespace CGOPA

variable {d : ℕ}

theorem proj_psd {P : Matrix (Fin d) (Fin d) ℂ} (hP : P * P = P ∧ P.IsHermitian) : P.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [hP.2.eq, hP.1] at h

theorem comm_proj_mul_psd {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P * P = P ∧ P.IsHermitian)
    (hQ : Q * Q = Q ∧ Q.IsHermitian) (hc : P * Q = Q * P) : (P * Q).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (P * Q)
  have e : (P * Q).conjTranspose * (P * Q) = P * Q := by
    rw [Matrix.conjTranspose_mul, hP.2.eq, hQ.2.eq, ← hc]
    calc P * Q * (P * Q) = P * (Q * P) * Q := by simp only [Matrix.mul_assoc]
      _ = P * (P * Q) * Q := by rw [hc]
      _ = (P * P) * (Q * Q) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by rw [hP.1, hQ.1]
  rwa [e] at h

theorem comm_proj_sym_psd {P Q : Matrix (Fin d) (Fin d) ℂ} (hP : P * P = P ∧ P.IsHermitian)
    (hQ : Q * Q = Q ∧ Q.IsHermitian) (hc : P * Q = Q * P) : (P * Q + Q * P).PosSemidef :=
  (comm_proj_mul_psd hP hQ hc).add (comm_proj_mul_psd hQ hP hc.symm)

theorem smul_psd {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

theorem knabe_core (G : ℕ → Matrix (Fin d) (Fin d) ℂ) (M : ℕ)
    (hG : ∀ k, k < M → G k * G k = G k ∧ (G k).IsHermitian)
    (hcomm : ∀ i j, j < M → i + 2 ≤ j → G i * G j = G j * G i)
    (Δ : ℝ) (hΔ : Δ ≤ 1)
    (hloc : ∀ k, k + 1 < M → ((G k + G (k+1)) ^ 2 - (Δ : ℂ) • (G k + G (k+1))).PosSemidef) :
    ∀ m, m < M → ((∑ k ∈ Finset.range (m+1), G k) ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) •
      (∑ k ∈ Finset.range (m+1), G k) - ((1 - Δ : ℝ) : ℂ) • G m).PosSemidef := by
  intro m
  induction m with
  | zero =>
    intro h0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    have e : G 0 ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) • G 0 - ((1 - Δ : ℝ) : ℂ) • G 0 =
        ((1 - Δ : ℝ) : ℂ) • G 0 := by
      rw [sq, (hG 0 h0).1]; push_cast; module
    rw [e]; exact smul_psd (proj_psd (hG 0 h0)) (by linarith)
  | succ m ih =>
    intro hm
    have IH := ih (by omega)
    have ha := (hG m (by omega)).1
    have hb := (hG (m+1) hm).1
    set s := ∑ k ∈ Finset.range m, G k with hs
    have far : (s * G (m+1) + G (m+1) * s).PosSemidef := by
      rw [hs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Matrix.posSemidef_sum _ fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      exact comm_proj_sym_psd (hG k (by omega)) (hG (m+1) hm) (hcomm k (m+1) hm (by omega))
    have loc := hloc m hm
    have e : (∑ k ∈ Finset.range (m + 1 + 1), G k) ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) •
        (∑ k ∈ Finset.range (m + 1 + 1), G k) - ((1 - Δ : ℝ) : ℂ) • G (m + 1) =
        ((∑ k ∈ Finset.range (m + 1), G k) ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) •
          (∑ k ∈ Finset.range (m + 1), G k) - ((1 - Δ : ℝ) : ℂ) • G m) +
        ((G m + G (m+1)) ^ 2 - (Δ : ℂ) • (G m + G (m+1))) + (s * G (m+1) + G (m+1) * s) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← hs]
      simp only [sq, add_mul, mul_add, ha, hb]
      push_cast
      module
    rw [e]; exact (IH.add loc).add far

end CGOPA

open scoped ComplexOrder

theorem solution {d m : ℕ} (F : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (hF : ∀ i, F i * F i = F i ∧ (F i).IsHermitian)
    (hcomm : ∀ i j : Fin m, i.val + 2 ≤ j.val → F i * F j = F j * F i)
    (Δ : ℝ) (hΔ : Δ ≤ 1)
    (hloc : ∀ i j : Fin m, j.val = i.val + 1 → ((F i + F j) ^ 2 - (Δ : ℂ) • (F i + F j)).PosSemidef) :
    ((∑ i, F i) ^ 2 - ((2 * Δ - 1 : ℝ) : ℂ) • ∑ i, F i).PosSemidef := by
  set G : ℕ → Matrix (Fin d) (Fin d) ℂ := fun k => if h : k < m then F ⟨k, h⟩ else 0 with hGdef
  have hsum : (∑ i, F i) = ∑ k ∈ Finset.range m, G k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => G k) m]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hGdef, i.isLt]
  rw [hsum]
  rcases m with _ | m
  · simpa using Matrix.PosSemidef.zero
  · have hG : ∀ k, k < m + 1 → G k * G k = G k ∧ (G k).IsHermitian := by
      intro k hk; simp only [hGdef, dif_pos hk]; exact hF _
    have core := CGOPA.knabe_core G (m+1) hG
      (fun i j hj hij => by
        simp only [hGdef, dif_pos hj, dif_pos (show i < m + 1 by omega)]
        exact hcomm ⟨i, by omega⟩ ⟨j, hj⟩ hij) Δ hΔ
      (fun k hk => by
        simp only [hGdef, dif_pos hk, dif_pos (show k < m + 1 by omega)]
        exact hloc ⟨k, by omega⟩ ⟨k+1, hk⟩ rfl) m (by omega)
    have h2 := CGOPA.smul_psd (CGOPA.proj_psd (hG m (by omega))) (c := 1 - Δ) (by linarith)
    have := core.add h2
    simpa using this
