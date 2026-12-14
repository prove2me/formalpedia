-- Prove2me | solution 1 for SteeringCondExp.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:55.755574+00:00
-- url     : https://prove2.me/submissions/8160835f-dbf5-4349-b24a-d3e8bfe48cfa

import Mathlib
import Definitions.hex_71.hex_b0.Def_SteeringCondExp_JBAlgebra

open SteeringCondExp.JB SteeringCondExp.JB.JBAlgebra

private lemma expand_U {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] (t : ℝ) (b y : N) :
    U (t • (jbone : N) - b) y =
      (t ^ 2) • y - (2 : ℝ) • jbmul b (t • y) + U b y := by
  have one_left (z : N) : jbmul jbone z = z := by rw [jbmul_comm, jbmul_one]
  simp only [U, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    one_left, jbmul_one, smul_sub, two_smul]
  simp only [smul_smul, pow_two]
  abel

theorem solution {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    [JBAlgebra N] (n : ℕ) (bs : Fin n → N) (hsum : ∑ i, bs i = jbone) (lam : Fin n → ℝ) :
    let b : N := ∑ i, lam i • bs i
    let c : N := ∑ i, (lam i ^ 2) • bs i
    c - jbmul b b = ∑ i, U (lam i • (jbone : N) - b) (bs i) := by
  dsimp only
  simp_rw [expand_U]
  simp only [U, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← map_sum, hsum, jbmul_one]
  simp only [two_smul]
  abel
