-- Prove2me | solution 1 for KleeWalkup67.FiveStep.faceOf_singleton_injective
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T19:54:00.09701+00:00
-- url     : https://prove2.me/submissions/e1f85b1b-ca8e-4cd4-bdb9-85a92700acf4

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_fd.hex_35.Thm_KleeWalkup67_FiveStep_dim_faceOf_eq_one
import Theorems.hex_4d.hex_bc.Thm_KleeWalkup67_FiveStep_ncard_extremePoints_faceOf_row

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma row_normal_ne_zero_inj {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (i : Fin n) : c i ≠ 0 := by
  intro h0
  obtain ⟨x, _, hx⟩ := hf.2 i
  obtain ⟨y, hy⟩ := hf.1
  have hy' : y ∈ Hirsch.Hpoly c e := interior_subset hy
  have h1 : ⟪c i, y⟫ ≤ e i := hy' i
  rw [h0] at h1 hx
  simp only [inner_zero_left] at h1 hx
  linarith

lemma inner_lt_of_mem_interior_inj {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ interior (Hirsch.Hpoly c e)) :
    ⟪c i, p⟫ < e i := by
  have hai : c i ≠ 0 := row_normal_ne_zero_inj c e hf i
  have hle : ⟪c i, p⟫ ≤ e i := interior_subset hp i
  by_contra hnot
  have heq : ⟪c i, p⟫ = e i := le_antisymm hle (not_lt.mp hnot)
  have hnhds : Hirsch.Hpoly c e ∈ nhds p := mem_interior_iff_mem_nhds.mp hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := ε / (2 * ‖c i‖) with hδ
  have hcpos : 0 < ‖c i‖ := norm_pos_iff.mpr hai
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hmem : p + δ • c i ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδpos.le]
    calc δ * ‖c i‖ = ε / (2 * ‖c i‖) * ‖c i‖ := by rw [hδ]
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hin : p + δ • c i ∈ Hirsch.Hpoly c e := hball hmem
  have hrow := hin i
  have hval : ⟪c i, p + δ • c i⟫ = e i + δ * ‖c i‖ ^ 2 := by
    rw [inner_add_right, inner_smul_right, heq, real_inner_self_eq_norm_sq]
  rw [hval] at hrow
  have hpos : 0 < δ * ‖c i‖ ^ 2 := by positivity
  linarith

/-- **The row faces of a bounded 2-dimensional facet presentation are distinct.**
The map `i ↦ faceOf c e {i}` is injective. -/
theorem faceOf_singleton_injective_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    Function.Injective (fun i : Fin n => faceOf c e {i}) := by
  classical
  intro i j hij
  by_contra hne
  have hni : c i ≠ 0 := row_normal_ne_zero_inj c e hf i
  have hnj : c j ≠ 0 := row_normal_ne_zero_inj c e hf j
  set F : Set (EuclideanSpace ℝ (Fin 2)) := faceOf c e {i} with hFdef
  have hdi : dim F = 1 := dim_faceOf_eq_one c e hf i
  have hdir : Module.finrank ℝ (affineSpan ℝ F).direction = 1 := hdi
  -- the direction of the affine hull is killed by any row bounding the face
  have hker_le : ∀ k : Fin n, (∀ x ∈ F, x ∈ faceOf c e {k}) →
      (affineSpan ℝ F).direction ≤ LinearMap.ker (innerSL ℝ (c k) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
    intro k hsub
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    have hx' : ⟪c k, x⟫ = e k := (hsub x hx).2 k (Finset.mem_singleton_self k)
    have hy' : ⟪c k, y⟫ = e k := (hsub y hy).2 k (Finset.mem_singleton_self k)
    change (innerSL ℝ (c k)) (x -ᵥ y) = 0
    rw [innerSL_apply_apply, vsub_eq_sub, inner_sub_right, hx', hy', sub_self]
  have hij' : faceOf c e {i} = faceOf c e {j} := hij
  have hsub_j : ∀ x ∈ F, x ∈ faceOf c e {j} := by
    intro x hx
    have hxi : x ∈ faceOf c e {i} := hx
    rwa [hij'] at hxi
  -- rank-nullity: the kernel of a nonzero functional on ℝ² has dimension 1
  have hker1 : ∀ k : Fin n, c k ≠ 0 →
      Module.finrank ℝ (LinearMap.ker (innerSL ℝ (c k) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) = 1 := by
    intro k hk
    set G : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (innerSL ℝ (c k) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) with hG
    have hGapply : ∀ x, G x = ⟪c k, x⟫ := by
      intro x
      rw [hG]
      exact innerSL_apply_apply ℝ (c k) x
    have hsurj : Function.Surjective G := by
      intro t
      refine ⟨(t / ‖c k‖ ^ 2) • c k, ?_⟩
      rw [hGapply, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcpos : ‖c k‖ ≠ 0 := norm_ne_zero_iff.mpr hk
      have hpos : ‖c k‖ ^ 2 ≠ 0 := pow_ne_zero 2 hcpos
      field_simp
    have hrank := LinearMap.finrank_range_add_finrank_ker G
    have hrange : LinearMap.range G = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrank
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hE, hR] at hrank
    omega
  have hD_eq_i : (affineSpan ℝ F).direction = LinearMap.ker (innerSL ℝ (c i) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :=
    Submodule.eq_of_le_of_finrank_eq (hker_le i (fun x hx => hx))
      (by rw [hdir, hker1 i hni])
  have hD_eq_j : (affineSpan ℝ F).direction = LinearMap.ker (innerSL ℝ (c j) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) :=
    Submodule.eq_of_le_of_finrank_eq (hker_le j hsub_j)
      (by rw [hdir, hker1 j hnj])
  have hker_eq : LinearMap.ker (innerSL ℝ (c i) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
      LinearMap.ker (innerSL ℝ (c j) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
    rw [← hD_eq_i, hD_eq_j]
  -- a kernel of an inner-product functional is the orthogonal complement of the line
  have hk_o : ∀ k : Fin n, LinearMap.ker (innerSL ℝ (c k) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
      (ℝ ∙ c k)ᗮ := by
    intro k
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    have h1 : (innerSL ℝ (c k) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) v = ⟪c k, v⟫ := innerSL_apply_apply ℝ (c k) v
    rw [h1]
    constructor
    · intro hv u hu
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left]
      simp [hv]
    · intro h
      exact h (c k) (Submodule.mem_span_singleton_self _)
  have hspan_eq : (ℝ ∙ c i : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = ℝ ∙ c j := by
    have h1 : (ℝ ∙ c i)ᗮ = (ℝ ∙ c j)ᗮ := by
      rw [← hk_o i, ← hk_o j, hker_eq]
    calc (ℝ ∙ c i) = ((ℝ ∙ c i)ᗮ)ᗮ := (Submodule.orthogonal_orthogonal _).symm
      _ = ((ℝ ∙ c j)ᗮ)ᗮ := by rw [h1]
      _ = ℝ ∙ c j := Submodule.orthogonal_orthogonal _
  have hmem : c i ∈ (ℝ ∙ c j : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hspan_eq]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hmem
  -- a point of the face: the face has two extreme points
  have hneF : F.Nonempty := by
    have hrow := ncard_extremePoints_faceOf_row c e hf hb i
    have h2 : (Set.extremePoints ℝ F).ncard = 2 := by
      rw [hFdef]
      exact hrow.1
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    rw [h0] at h2
    simp at h2
  obtain ⟨x, hx⟩ := hneF
  have hxi : ⟪c i, x⟫ = e i := hx.2 i (Finset.mem_singleton_self i)
  have hxj : ⟪c j, x⟫ = e j := (hsub_j x hx).2 j (Finset.mem_singleton_self j)
  have he : e i = lam * e j := by
    have h2 : ⟪c i, x⟫ = lam * ⟪c j, x⟫ := by
      rw [← hlam, inner_smul_left]
      simp
    rw [← hxi, h2, hxj]
  have hlam0 : lam ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hlam
    exact hni hlam.symm
  -- the sign of lam from an interior point
  obtain ⟨p, hp⟩ := hf.1
  have hpi : ⟪c i, p⟫ < e i := inner_lt_of_mem_interior_inj c e hf i p hp
  have hpj : ⟪c j, p⟫ < e j := inner_lt_of_mem_interior_inj c e hf j p hp
  have hlam_pos : 0 < lam := by
    have h2 : ⟪c i, p⟫ = lam * ⟪c j, p⟫ := by
      rw [← hlam, inner_smul_left]
      simp
    have h3 : lam * ⟪c j, p⟫ < lam * e j := by
      rw [← h2, ← he]
      exact hpi
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h4 : lam * e j < lam * ⟪c j, p⟫ := by
        exact mul_lt_mul_of_neg_left hpj hlt
      linarith
    · rw [heq, zero_mul] at h3
      simp at h3
  -- irredundance of row i is violated
  obtain ⟨q, hq, hqi⟩ := hf.2 i
  have hqj : ⟪c j, q⟫ ≤ e j := hq j (Ne.symm hne)
  have h1 : ⟪c i, q⟫ ≤ e i := by
    have h2 : ⟪c i, q⟫ = lam * ⟪c j, q⟫ := by
      rw [← hlam, inner_smul_left]
      simp
    rw [h2, he]
    exact mul_le_mul_of_nonneg_left hqj hlam_pos.le
  linarith

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **The row faces of a bounded 2-dimensional facet presentation are distinct.** -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e)
    (hb : Bornology.IsBounded (Hirsch.Hpoly c e)) :
    Function.Injective (fun i : Fin n => KleeWalkup67.FiveStep.faceOf c e {i}) :=
  faceOf_singleton_injective_aux c e hf hb