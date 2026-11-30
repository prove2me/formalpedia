-- Prove2me | solution 1 for SubdetDiameter.Gauss.tight_basis
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:41:58.817486+00:00
-- url     : https://prove2.me/submissions/a5712c6f-ee20-436e-a9c3-8c42b2792c2c

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)) :
    ∃ r : Fin n → Fin m, (∀ k, ⟪SubdetDiameter.Polytope.rowVec A (r k), v⟫ = b (r k)) ∧
      (A.submatrix r id).det ≠ 0 := by
  classical
  set a := SubdetDiameter.Polytope.rowVec A with ha
  have hvP : v ∈ Hirsch.Hpoly a b := hv.1
  let ι := {i : Fin m // ⟪a i, v⟫ = b i}
  let f : ι → EuclideanSpace ℝ (Fin n) := fun i => a i.1
  have hspan : Submodule.span ℝ (Set.range f) = ⊤ := by
    by_contra hne
    have hW : (Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥ := by
      intro h; exact hne (Submodule.orthogonal_eq_bot_iff.1 h)
    obtain ⟨d, hdW, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have horth : ∀ i : ι, ⟪a i.1, d⟫ = 0 := fun i =>
      (Submodule.mem_orthogonal _ _).1 hdW _ (Submodule.subset_span ⟨i, rfl⟩)
    have hev : ∀ᶠ t in nhds (0:ℝ), ∀ i, ⟪a i, v⟫ + t * ⟪a i, d⟫ ≤ b i ∧
        ⟪a i, v⟫ - t * ⟪a i, d⟫ ≤ b i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : ⟪a i, v⟫ = b i
      · have := horth ⟨i, hi⟩
        simp only at this
        exact Filter.Eventually.of_forall (fun t => by rw [this, hi]; simp)
      · have hlt : ⟪a i, v⟫ < b i := lt_of_le_of_ne (hvP i) hi
        have h1 : Filter.Tendsto (fun t : ℝ => ⟪a i, v⟫ + t * ⟪a i, d⟫) (nhds 0)
            (nhds (⟪a i, v⟫ + 0 * ⟪a i, d⟫)) := by
          exact (tendsto_const_nhds.add (Filter.tendsto_id.mul tendsto_const_nhds))
        have h2 : Filter.Tendsto (fun t : ℝ => ⟪a i, v⟫ - t * ⟪a i, d⟫) (nhds 0)
            (nhds (⟪a i, v⟫ - 0 * ⟪a i, d⟫)) := by
          exact (tendsto_const_nhds.sub (Filter.tendsto_id.mul tendsto_const_nhds))
        simp only [zero_mul, add_zero, sub_zero] at h1 h2
        filter_upwards [h1.eventually_lt_const hlt, h2.eventually_lt_const hlt] with t ht1 ht2
        exact ⟨ht1.le, ht2.le⟩
    obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hev
    have ht := hε' (y := ε / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    have hp : v + (ε / 2) • d ∈ Hirsch.Hpoly a b := by
      intro i; rw [inner_add_right, inner_smul_right]; exact (ht i).1
    have hm : v - (ε / 2) • d ∈ Hirsch.Hpoly a b := by
      intro i; rw [inner_sub_right, inner_smul_right]; exact (ht i).2
    have hseg : v ∈ openSegment ℝ (v - (ε / 2) • d) (v + (ε / 2) • d) :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
    have := (mem_extremePoints.1 hv).2 _ hm _ hp hseg
    have h3 : (ε / 2) • d = 0 := by
      have := this.2
      have h4 : v + (ε / 2) • d - v = 0 := by rw [this]; simp
      simpa using h4
    rcases smul_eq_zero.1 h3 with h | h
    · linarith
    · exact hd0 h
  obtain ⟨κ, g, hg, hsp, hli⟩ := exists_linearIndependent' ℝ f
  rw [hspan] at hsp
  have : Finite κ := Finite.of_injective g hg
  let _ : Fintype κ := Fintype.ofFinite κ
  let B := Module.Basis.mk hli (by rw [hsp])
  have hcard : Fintype.card κ = n := by
    have := Module.finrank_eq_card_basis B
    rw [finrank_euclideanSpace_fin] at this
    exact this.symm
  let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun k => (g (e k)).1, fun k => (g (e k)).2, ?_⟩
  have hli2 : LinearIndependent ℝ (fun k => a (g (e k)).1) := hli.comp e e.injective
  have hli3 : LinearIndependent ℝ
      (fun k => ((A.submatrix (fun k => (g (e k)).1) id).map (fun x : ℤ => (x : ℝ))) k) := by
    have := hli2.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker
    have heq : (fun k => ((A.submatrix (fun k => (g (e k)).1) id).map (fun x : ℤ => (x : ℝ))) k)
        = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ (fun k => a (g (e k)).1) := by
      funext k; funext j; simp [a, SubdetDiameter.Polytope.rowVec]
    rw [heq]; exact this
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hli3
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  intro h0
  have hc := Int.cast_det (R := ℝ) (A.submatrix (fun k => (g (e k)).1) id)
  rw [h0] at hc
  have : ((A.submatrix (fun k => (g (e k)).1) id).map (fun x : ℤ => (x : ℝ))).det = 0 := by
    rw [← hc]; simp
  exact hu.ne_zero this
