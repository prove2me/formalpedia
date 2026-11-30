-- Prove2me | solution 1 for MildHamilton.Main.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:36:39.484142+00:00
-- url     : https://prove2.me/submissions/82b18edf-356f-4ff8-92bd-4ed20f6c4a89

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
open Matrix

namespace MHx_ME


/-- Rayleigh bound below the top eigenvector. -/
theorem rayleigh_second {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (hn : 1 < Fintype.card V) (x : V → ℝ)
    (hx : (hA.eigenvectorBasis
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, by omega⟩)).ofLp ⬝ᵥ x = 0) :
    x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues₀ ⟨1, hn⟩ * (x ⬝ᵥ x) := by
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) with he
  set b := hA.eigenvectorBasis
  set u : V → V → ℝ := fun j => (b j).ofLp
  set c : V → ℝ := fun j => u j ⬝ᵥ x
  have hcomp : x = ∑ j, c j • u j := by
    have h := b.sum_repr' (WithLp.toLp 2 x)
    have h2 := congrArg WithLp.ofLp h
    rw [WithLp.ofLp_sum] at h2
    simp only [WithLp.ofLp_smul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [c, u, dotProduct_comm]
  have hAx : A *ᵥ x = ∑ j, (hA.eigenvalues j * c j) • u j := by
    conv_lhs => rw [hcomp]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul]
    have := hA.mulVec_eigenvectorBasis j
    simp only [u]
    rw [this, smul_smul, mul_comm]
  have hq : x ⬝ᵥ (A *ᵥ x) = ∑ j, hA.eigenvalues j * c j ^ 2 := by
    rw [hAx, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring
  have hn2 : x ⬝ᵥ x = ∑ j, c j ^ 2 := by
    conv_lhs => arg 1; rw [hcomp]
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    ring
  rw [hq, hn2, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = e ⟨0, by omega⟩
  · have : c j = 0 := by rw [hj]; exact hx
    simp [this]
  · have hle : hA.eigenvalues j ≤ hA.eigenvalues₀ ⟨1, hn⟩ := by
      show hA.eigenvalues₀ (e.symm j) ≤ _
      apply hA.eigenvalues₀_antitone
      show (1 : ℕ) ≤ (e.symm j).val
      by_contra h0
      apply hj
      have h1 : e.symm j = ⟨0, by omega⟩ := Fin.ext (by simp only; omega)
      rw [← h1, e.apply_symm_apply]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)


theorem hAdj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix

/-- Twice the Laplacian quadratic form. -/
noncomputable def Q2 {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ v, ∑ w, A v w * (x v - x w) ^ 2

theorem Q2_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    Q2 (G.adjMatrix ℝ) x = 2 * (∑ v, (G.degree v : ℝ) * x v ^ 2 - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) := by
  have hrow : ∀ v, ∑ w, G.adjMatrix ℝ v w = (G.degree v : ℝ) := by
    intro v
    have := SimpleGraph.adjMatrix_mulVec_const_apply (G := G) (α := ℝ) (a := 1) (v := v)
    simpa [Matrix.mulVec, dotProduct] using this
  have hsymm : ∀ v w, G.adjMatrix ℝ v w = G.adjMatrix ℝ w v := by
    intro v w; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have e1 : ∑ v, ∑ w, G.adjMatrix ℝ v w * x v ^ 2 = ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul, hrow]
  have e2 : ∑ v, ∑ w, G.adjMatrix ℝ v w * x w ^ 2 = ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp_rw [hsymm _ v]
    rw [← Finset.sum_mul, hrow]
  have e3 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = ∑ v, ∑ w, G.adjMatrix ℝ v w * (x v * x w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  have : Q2 (G.adjMatrix ℝ) x = ∑ v, ∑ w, G.adjMatrix ℝ v w * x v ^ 2
      - 2 * ∑ v, ∑ w, G.adjMatrix ℝ v w * (x v * x w)
      + ∑ v, ∑ w, G.adjMatrix ℝ v w * x w ^ 2 := by
    simp only [Q2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [this, e1, e2, e3]; ring

theorem Q2_affine {V : Type*} [Fintype V] (A : Matrix V V ℝ) (x : V → ℝ) (a k : ℝ) :
    Q2 A (fun v => a + k * x v) = k ^ 2 * Q2 A x := by
  simp only [Q2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

theorem Q2_lower {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 1 < Fintype.card V) (x : V → ℝ)
    (hx : ((hAdj G).eigenvectorBasis
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, by omega⟩)).ofLp ⬝ᵥ x = 0) :
    2 * ((G.minDegree : ℝ) -
      (hAdj G).eigenvalues₀ ⟨1, hn⟩) * (x ⬝ᵥ x)
      ≤ Q2 (G.adjMatrix ℝ) x := by
  have hR := rayleigh_second (G.adjMatrix ℝ) (hAdj G) hn x hx
  have hdeg : (G.minDegree : ℝ) * (x ⬝ᵥ x) ≤ ∑ v, (G.degree v : ℝ) * x v ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hd : (G.minDegree : ℝ) ≤ G.degree v := by exact_mod_cast G.minDegree_le_degree v
    nlinarith [sq_nonneg (x v), mul_self_nonneg (x v)]
  rw [Q2_eq]
  nlinarith



/-- Probe: counting cut edges via the indicator quadratic form. -/
theorem cut_count {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    ∑ v, ∑ w, G.adjMatrix ℝ v w * ((if v ∈ S then (1:ℝ) else 0) - (if w ∈ S then 1 else 0)) ^ 2
      = 2 * ((G.interedges S Sᶜ).card : ℝ) := by
  have hsymm : ∀ v w, G.adjMatrix ℝ v w = G.adjMatrix ℝ w v := by
    intro v w; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]
  have hpt : ∀ v w, G.adjMatrix ℝ v w * ((if v ∈ S then (1:ℝ) else 0) - (if w ∈ S then 1 else 0)) ^ 2
      = (if v ∈ S then (if w ∈ Sᶜ then G.adjMatrix ℝ v w else 0) else 0)
        + (if w ∈ S then (if v ∈ Sᶜ then G.adjMatrix ℝ w v else 0) else 0) := by
    intro v w
    rw [hsymm v w]
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp [hv, hw]
  have hcard : ((G.interedges S Sᶜ).card : ℝ) = ∑ v ∈ S, ∑ w ∈ Sᶜ, G.adjMatrix ℝ v w := by
    rw [SimpleGraph.interedges, Rel.interedges, Finset.card_filter, Finset.sum_product]
    push_cast
    simp [SimpleGraph.adjMatrix_apply]
  have h1 : ∑ v, ∑ w, (if v ∈ S then (if w ∈ Sᶜ then G.adjMatrix ℝ v w else 0) else 0)
      = ∑ v ∈ S, ∑ w ∈ Sᶜ, G.adjMatrix ℝ v w := by
    have key : ∀ (T : Finset V) (f : V → ℝ), (∑ v, if v ∈ T then f v else 0) = ∑ v ∈ T, f v := by
      intro T f
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← key S (fun v => ∑ w ∈ Sᶜ, G.adjMatrix ℝ v w)]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs
    · exact key Sᶜ (fun w => G.adjMatrix ℝ v w)
    · simp
  simp_rw [hpt, Finset.sum_add_distrib]
  rw [h1, Finset.sum_comm (f := fun v w => if w ∈ S then (if v ∈ Sᶜ then G.adjMatrix ℝ w v else 0) else 0), h1,
    hcard]
  ring

end MHx_ME

open MHx_ME in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 < Fintype.card V)
    (hgap : MildHamilton.Main.adjEigenvalues G ⟨1, hn⟩ < (G.minDegree : ℝ)) :
    MildHamilton.Main.IsCutDense G (((G.minDegree : ℝ) - MildHamilton.Main.adjEigenvalues G ⟨1, hn⟩) /
      (Fintype.card V : ℝ)) := by
  intro S
  have hlam : MildHamilton.Main.adjEigenvalues G ⟨1, hn⟩ = (hAdj G).eigenvalues₀ ⟨1, hn⟩ := rfl
  rw [hlam] at hgap ⊢
  set lam := (hAdj G).eigenvalues₀ ⟨1, hn⟩
  set δ : ℝ := (G.minDegree : ℝ)
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have npos : 0 < n := by rw [hn_def]; exact_mod_cast (show 0 < Fintype.card V by omega)
  set s : ℝ := (S.card : ℝ)
  set E : ℝ := ((G.interedges S Sᶜ).card : ℝ)
  suffices H : (δ - lam) / n * s * (n - s) ≤ E by
    convert H using 2
    · rw [@Finset.card_compl V (fun a b => Classical.propDecidable (a = b))]
      push_cast [Finset.card_le_univ S]; rfl
    · congr 1
      ext x
      simp [SimpleGraph.interedges, Rel.interedges]
  set ind : V → ℝ := fun v => if v ∈ S then 1 else 0
  have hind : ∑ v, ind v = s := by
    simp only [ind]; rw [Finset.sum_boole]; simp [s]
  set z : V → ℝ := fun v => ind v - s / n
  have hzsum : ∑ v, z v = 0 := by
    simp only [z, Finset.sum_sub_distrib, hind, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hn_def]; field_simp; ring
  have hzz : z ⬝ᵥ z = s * (n - s) / n := by
    have hpt : ∀ v, z v * z v = ind v * (1 - 2 * (s / n)) + (s / n) ^ 2 := by
      intro v; simp only [z, ind]; split_ifs <;> ring
    simp only [dotProduct, hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hind, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← hn_def]; field_simp; ring
  have hQz : Q2 (G.adjMatrix ℝ) z = 2 * E := by
    have : z = fun v => (-(s / n)) + 1 * ind v := by funext v; simp only [z]; ring
    rw [this, Q2_affine, one_pow, one_mul]
    exact cut_count G S
  set u : V → ℝ := ((hAdj G).eigenvectorBasis
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) ⟨0, by omega⟩)).ofLp
  obtain ⟨α, hαd⟩ : ∃ a : ℝ, a = u ⬝ᵥ z := ⟨_, rfl⟩
  obtain ⟨β, hβd⟩ : ∃ a : ℝ, a = u ⬝ᵥ (fun _ => (1 : ℝ)) := ⟨_, rfl⟩
  have hgoal_of : (δ - lam) * (z ⬝ᵥ z) ≤ E → (δ - lam) / n * s * (n - s) ≤ E := by
    intro h; rw [hzz] at h
    calc (δ - lam) / n * s * (n - s) = (δ - lam) * (s * (n - s) / n) := by field_simp
      _ ≤ E := h
  apply hgoal_of
  by_cases hα : α = 0
  · have h := Q2_lower G hn z (hαd ▸ hα)
    rw [hQz] at h
    linarith
  · set w : V → ℝ := fun v => α + (-β) * z v
    have huw : u ⬝ᵥ w = 0 := by
      have : u ⬝ᵥ w = α * (u ⬝ᵥ fun _ => (1 : ℝ)) + (-β) * (u ⬝ᵥ z) := by
        simp only [w, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        ring
      rw [this, ← hαd, ← hβd]; ring
    have hww : w ⬝ᵥ w = α ^ 2 * n + β ^ 2 * (z ⬝ᵥ z) := by
      have hpt : ∀ v, w v * w v = α ^ 2 + (-2 * α * β) * z v + β ^ 2 * (z v * z v) := by
        intro v; simp only [w]; ring
      simp only [dotProduct, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hzsum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← hn_def]; ring
    have h := Q2_lower G hn w huw
    have hQw : Q2 (G.adjMatrix ℝ) w = β ^ 2 * (2 * E) := by
      rw [show w = fun v => α + (-β) * z v from rfl, Q2_affine, hQz, neg_sq]
    rw [hQw, hww] at h
    have hα2 : 0 < α ^ 2 := by positivity
    have hgap' : 0 < δ - lam := by linarith
    have hzz0 : 0 ≤ z ⬝ᵥ z := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun v _ => mul_self_nonneg _
    have key : 0 < β ^ 2 * (E - (δ - lam) * (z ⬝ᵥ z)) := by nlinarith [mul_pos hgap' (mul_pos hα2 npos)]
    have hb : 0 ≤ β ^ 2 := sq_nonneg _
    by_contra hcon
    push Not at hcon
    nlinarith
