-- Prove2me | solution 1 for Golovanov2026ParallelSum.coefficient_ring_realization
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:16:44.33047+00:00
-- url     : https://prove2.me/submissions/1a2f2993-fb84-4d1d-a88a-9d6b7500dcc0

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution {K : Type*} [Ring K] [Nontrivial K] (i : K)
    (hi : 2 * i = 1) (hi' : i * 2 = 1) (Q : K) :
    let N : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let CQ : Matrix (Fin 3) (Fin 3) K := !![-Q, 1, 0; -Q ^ 2, Q, 0; 1, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; i, 0, i * Q; -(i * Q), 1, i * Q ^ 2]
    let RQ : Matrix (Fin 3) (Fin 3) K := !![0, i, 0; 0, i * Q, 0; 0, 0, 0]
    let G : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 2, 0, 0; 0, 0, 0]
    N ^ 3 = 0 ∧ N ^ 2 ≠ 0 ∧ CQ ^ 3 = 0 ∧ CQ ^ 2 ≠ 0 ∧ (N + CQ) * B = 1 ∧ B * (N + CQ) = 1 ∧
      N * B * CQ = RQ ∧ RQ * G * RQ = RQ ∧ G * RQ * G = G ∧ G * G = 0 ∧ RQ * G ≠ G * RQ := by
  intro N CQ B RQ G
  have hc : ∀ x : K, x * i = i * x := by
    intro x
    calc x * i = (i * 2) * x * i := by rw [hi', one_mul]
      _ = i * x * (2 * i) := by noncomm_ring
      _ = i * x := by rw [hi, mul_one]
  have hl : ∀ x y : K, x * (i * y) = i * (x * y) := by
    intro x y; rw [← mul_assoc, hc, mul_assoc]
  have hh : ∀ x : K, i * x + i * x = x := by
    intro x; rw [← add_mul, ← two_mul, hi, one_mul]
  have h2 : ∀ x : K, i * (2 * x) = x := by intro x; rw [← mul_assoc, hi', one_mul]
  have h2' : ∀ x : K, 2 * (i * x) = x := by intro x; rw [← mul_assoc, hi, one_mul]
  have h3 : ∀ x : K, x * 2 = 2 * x := by intro x; noncomm_ring
  have hh' : ∀ x : K, -(i * x) + x = i * x := by
    intro x; nth_rewrite 2 [← hh x]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h; have := congrFun (congrFun h 0) 2; simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · ext a b; fin_cases a <;> fin_cases b <;> simp [CQ, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] <;> noncomm_ring
  · intro h; have := congrFun (congrFun h 2) 1; simp [CQ, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · ext a b; fin_cases a <;> fin_cases b <;> simp [N, CQ, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> simp only [hc, hl, mul_assoc, pow_two, one_add_one_eq_two, hi, hi', h2, h2', hh, hh', h3, mul_one, one_mul] <;> first | abel1 | (rw [add_left_comm, hh]; abel1) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; done) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; abel1) | (simp only [two_nsmul, two_zsmul, two_smul, hh]; done) | noncomm_ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [N, CQ, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> simp only [hc, hl, mul_assoc, pow_two, one_add_one_eq_two, hi, hi', h2, h2', hh, hh', h3, mul_one, one_mul] <;> first | abel1 | (rw [add_left_comm, hh]; abel1) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; done) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; abel1) | (simp only [two_nsmul, two_zsmul, two_smul, hh]; done) | noncomm_ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [N, CQ, B, RQ, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp only [hc, hl, mul_assoc, pow_two, one_add_one_eq_two, hi, hi', h2, h2', hh, hh', h3, mul_one, one_mul] <;> first | abel1 | (rw [add_left_comm, hh]; abel1) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; done) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; abel1) | (simp only [two_nsmul, two_zsmul, two_smul, hh]; done) | noncomm_ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [G, RQ, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp only [hc, hl, mul_assoc, pow_two, one_add_one_eq_two, hi, hi', h2, h2', hh, hh', h3, mul_one, one_mul] <;> first | abel1 | (rw [add_left_comm, hh]; abel1) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; done) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; abel1) | (simp only [two_nsmul, two_zsmul, two_smul, hh]; done) | noncomm_ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [G, RQ, Matrix.mul_apply, Fin.sum_univ_succ] <;> simp only [hc, hl, mul_assoc, pow_two, one_add_one_eq_two, hi, hi', h2, h2', hh, hh', h3, mul_one, one_mul] <;> first | abel1 | (rw [add_left_comm, hh]; abel1) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; done) | (abel_nf; simp only [two_nsmul, two_zsmul, two_smul, hh, neg_one_zsmul, neg_one_smul]; abel1) | (simp only [two_nsmul, two_zsmul, two_smul, hh]; done) | noncomm_ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [G, Matrix.mul_apply, Fin.sum_univ_succ]
  · intro h; have := congrFun (congrFun h 0) 0; simp [G, RQ, Matrix.mul_apply, Fin.sum_univ_succ, hi'] at this


