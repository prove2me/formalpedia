-- Prove2me | solution 1 for TaitTobin.Irregularity.hong_inequality
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:55:51.347706+00:00
-- url     : https://prove2.me/submissions/d1c35c1a-70ba-4bb5-9422-4570b1630b73

import Mathlib
import Definitions.hex_36.hex_c7.Def_TaitTobin_Irregularity_Setting

open Classical WangKangXue.SpectralTuran

lemma hong_degree_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) {i j : Fin n}
    (hij : i ≠ j) : 0 < G.degree i := by
  obtain ⟨p⟩ := hG.preconnected i j
  cases p with
  | nil => exact absurd rfl hij
  | cons h _ => exact (G.degree_pos_iff_exists_adj i).2 ⟨_, h⟩

lemma hong_nbr_sum {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (j : Fin n) :
    ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) - ((n : ℝ) - 1) := by
  have hper : ∀ i : Fin n,
      (if G.Adj j i then (G.degree i : ℝ) else 0) + 1 - (if G.Adj j i then (1 : ℝ) else 0) ≤
        (G.degree i : ℝ) + (if i = j then 1 - (G.degree j : ℝ) else 0) := by
    intro i
    by_cases hij : i = j
    · subst hij; simp
    · by_cases ha : G.Adj j i
      · simp [ha, hij]
      · have := hong_degree_pos G hG hij
        have : (1 : ℝ) ≤ G.degree i := by exact_mod_cast this
        simp [ha, hij]; linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hsum
  have h1 : ∑ i, (if G.Adj j i then (G.degree i : ℝ) else 0) =
      ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ) := by
    rw [← Finset.sum_filter, SimpleGraph.neighborFinset_eq_filter]
  have h2 : ∑ i, (if G.Adj j i then (1 : ℝ) else 0) = (G.degree j : ℝ) := by
    rw [← Finset.sum_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]; simp
  have h3 : ∑ i, (G.degree i : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [h1, h2, h3] at hsum
  simp at hsum
  linarith

lemma hong_key {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) (μ : ℝ) (x : Fin n → ℝ)
    (hx : (G.adjMatrix ℝ).mulVec x = μ • x) :
    μ ^ 2 * ∑ i, x i ^ 2 ≤ (2 * (G.edgeFinset.card : ℝ) - ((n : ℝ) - 1)) * ∑ i, x i ^ 2 := by
  have hrow : ∀ i, μ * x i = ∑ j ∈ G.neighborFinset i, x j := by
    intro i
    have := congrFun hx i
    rw [SimpleGraph.adjMatrix_mulVec_apply] at this
    simpa using this.symm
  have hcs : ∀ i, μ ^ 2 * x i ^ 2 ≤ (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, x j ^ 2 := by
    intro i
    have := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset i) (f := x)
    rw [← hrow i, SimpleGraph.card_neighborFinset_eq_degree] at this
    calc μ ^ 2 * x i ^ 2 = (μ * x i) ^ 2 := by ring
      _ ≤ _ := this
  have hswap : ∑ i, (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, x j ^ 2 =
      ∑ j, x j ^ 2 * ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ) := by
    simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : G.Adj i j
    · simp [h, h.symm, mul_comm]
    · have h' : ¬ G.Adj j i := fun h' => h h'.symm
      simp [h, h']
  calc μ ^ 2 * ∑ i, x i ^ 2 = ∑ i, μ ^ 2 * x i ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i, (G.degree i : ℝ) * ∑ j ∈ G.neighborFinset i, x j ^ 2 :=
        Finset.sum_le_sum fun i _ => hcs i
    _ = ∑ j, x j ^ 2 * ∑ i ∈ G.neighborFinset j, (G.degree i : ℝ) := hswap
    _ ≤ ∑ j, x j ^ 2 * (2 * (G.edgeFinset.card : ℝ) - ((n : ℝ) - 1)) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hong_nbr_sum G hG j) (sq_nonneg _)
    _ = _ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    specRad G ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) - ((n : ℝ) - 1) := by
  have hn : 0 < Fintype.card (Fin n) := Fintype.card_pos_iff.2 hG.nonempty
  have hA := G.isHermitian_adjMatrix ℝ
  set k : Fin n := (Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, hn⟩
  have hev : hA.eigenvalues k = specRad G := by
    simp only [Matrix.IsHermitian.eigenvalues, specRad, dif_pos hn, k, Equiv.symm_apply_apply]
  set v := hA.eigenvectorBasis k
  have hv := hA.mulVec_eigenvectorBasis k
  have hnorm : ∑ i, (v : Fin n → ℝ) i ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have := congrArg (· ^ 2) h1
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  have := hong_key G hG (hA.eigenvalues k) (v : Fin n → ℝ) hv
  rw [hnorm, hev] at this
  simpa using this
