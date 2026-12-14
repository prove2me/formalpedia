-- Prove2me | solution 1 for KleeWalkup67.FiveStep.dim_faceOf_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T18:30:07.240221+00:00
-- url     : https://prove2.me/submissions/944428c9-15b8-43d6-9fc7-653cab40fadd

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma row_normal_ne_zero_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (i : Fin n) : c i ≠ 0 := by
  intro h0
  obtain ⟨x, _, hx⟩ := hf.2 i
  obtain ⟨y, hy⟩ := hf.1
  have hy' : y ∈ Hirsch.Hpoly c e := interior_subset hy
  have h1 : ⟪c i, y⟫ ≤ e i := hy' i
  rw [h0] at h1 hx
  simp only [inner_zero_left] at h1 hx
  linarith

lemma inner_lt_of_mem_interior_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (i : Fin n)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ interior (Hirsch.Hpoly c e)) :
    ⟪c i, p⟫ < e i := by
  have hai : c i ≠ 0 := row_normal_ne_zero_aux c e hf i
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

lemma faceOf_not_subsingleton_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : Fin n → ℝ) (hf : IsFacetPresentation c e) (i : Fin n) :
    ¬ (faceOf c e {i}).Subsingleton := by
  classical
  intro hsub
  obtain ⟨p, hp⟩ := hf.1
  obtain ⟨q, hq_others, hq_i⟩ := hf.2 i
  have hpi : ⟪c i, p⟫ < e i := inner_lt_of_mem_interior_aux c e hf i p hp
  have hp_le : ∀ j, ⟪c j, p⟫ ≤ e j := fun j => interior_subset hp j
  have hne_qp : q - p ≠ 0 := by
    intro h
    have hqp : q = p := sub_eq_zero.mp h
    have : ⟪c i, q⟫ = ⟪c i, p⟫ := by rw [hqp]
    linarith
  set u : EuclideanSpace ℝ (Fin 2) := !₂[-(q - p) 1, (q - p) 0] with hu
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 : u 0 = 0 := by rw [h]; rfl
    have h1 : u 1 = 0 := by rw [h]; rfl
    rw [hu] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_eq_zero] at h0 h1
    apply hne_qp
    ext j
    fin_cases j
    · simp [h1]
    · simp [h0]
  have hu_orth : ⟪u, q - p⟫ = 0 := by
    rw [hu]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have hnhds : interior (Hirsch.Hpoly c e) ∈ nhds p := isOpen_interior.mem_nhds hp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  set δ : ℝ := ε / (2 * ‖u‖) with hδdef
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hδpos : 0 < δ := by
    rw [hδdef]
    positivity
  have hmem : p + δ • u ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδpos.le]
    calc δ * ‖u‖ = ε / (2 * ‖u‖) * ‖u‖ := by rw [hδdef]
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hp' : p + δ • u ∈ interior (Hirsch.Hpoly c e) := hball hmem
  set p' : EuclideanSpace ℝ (Fin 2) := p + δ • u with hp'def
  have hp'le : ∀ j, ⟪c j, p'⟫ ≤ e j := fun j => interior_subset hp' j
  have hp'i : ⟪c i, p'⟫ < e i := inner_lt_of_mem_interior_aux c e hf i p' hp'
  set t : ℝ := (e i - ⟪c i, p⟫) / (⟪c i, q⟫ - ⟪c i, p⟫) with ht
  set t' : ℝ := (e i - ⟪c i, p'⟫) / (⟪c i, q⟫ - ⟪c i, p'⟫) with ht'
  have hden1 : 0 < ⟪c i, q⟫ - ⟪c i, p⟫ := by linarith
  have hden2 : 0 < ⟪c i, q⟫ - ⟪c i, p'⟫ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden1
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hden1]
    linarith
  have ht'0 : 0 < t' := div_pos (by linarith) hden2
  have ht'1 : t' < 1 := by
    rw [ht', div_lt_one hden2]
    linarith
  set z : EuclideanSpace ℝ (Fin 2) := p + t • (q - p) with hzdef
  set z' : EuclideanSpace ℝ (Fin 2) := p' + t' • (q - p') with hz'def
  have hz_mem : z ∈ faceOf c e {i} := by
    refine ⟨?_, ?_⟩
    · intro j
      have hrepr : ⟪c j, z⟫ = ⟪c j, p⟫ + t * (⟪c j, q⟫ - ⟪c j, p⟫) := by
        rw [hzdef, inner_add_right, inner_smul_right, inner_sub_right]
      rw [hrepr]
      by_cases hj : j = i
      · subst hj
        rw [ht]
        have hcancel : (e j - ⟪c j, p⟫) / (⟪c j, q⟫ - ⟪c j, p⟫) * (⟪c j, q⟫ - ⟪c j, p⟫)
            = e j - ⟪c j, p⟫ := by field_simp
        rw [hcancel]
        ring_nf
        simp
      · have hqj : ⟪c j, q⟫ ≤ e j := hq_others j hj
        have hpj : ⟪c j, p⟫ ≤ e j := hp_le j
        nlinarith [ht0, ht1]
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      have hrepr : ⟪c j, z⟫ = ⟪c j, p⟫ + t * (⟪c j, q⟫ - ⟪c j, p⟫) := by
        rw [hzdef, inner_add_right, inner_smul_right, inner_sub_right]
      rw [hrepr, ht]
      field_simp
      ring
  have hz'_mem : z' ∈ faceOf c e {i} := by
    refine ⟨?_, ?_⟩
    · intro j
      have hrepr : ⟪c j, z'⟫ = ⟪c j, p'⟫ + t' * (⟪c j, q⟫ - ⟪c j, p'⟫) := by
        rw [hz'def, inner_add_right, inner_smul_right, inner_sub_right]
      rw [hrepr]
      by_cases hj : j = i
      · subst hj
        rw [ht']
        have hcancel : (e j - ⟪c j, p'⟫) / (⟪c j, q⟫ - ⟪c j, p'⟫) * (⟪c j, q⟫ - ⟪c j, p'⟫)
            = e j - ⟪c j, p'⟫ := by field_simp
        rw [hcancel]
        ring_nf
        simp
      · have hqj : ⟪c j, q⟫ ≤ e j := hq_others j hj
        have hpj : ⟪c j, p'⟫ ≤ e j := hp'le j
        nlinarith [ht'0, ht'1]
    · intro j hj
      rw [Finset.mem_singleton] at hj
      subst hj
      have hrepr : ⟪c j, z'⟫ = ⟪c j, p'⟫ + t' * (⟪c j, q⟫ - ⟪c j, p'⟫) := by
        rw [hz'def, inner_add_right, inner_smul_right, inner_sub_right]
      rw [hrepr, ht']
      field_simp
      ring
  have hne : z ≠ z' := by
    intro hzz
    have hid : z - z' = (t - t') • (q - p) - (δ * (1 - t')) • u := by
      rw [hzdef, hz'def, hp'def]
      module
    have hinner : ⟪z - z', q - p⟫ = (t - t') * ‖q - p‖ ^ 2 := by
      rw [hid, inner_sub_left, inner_smul_left, inner_smul_left, hu_orth]
      simp
    rw [hzz, sub_self, inner_zero_left] at hinner
    have hnorm : (‖q - p‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne_qp)
    have htt : t - t' = 0 := by
      rcases mul_eq_zero.mp hinner.symm with h | h
      · exact h
      · exact absurd h hnorm
    have hsub : (t - t') • (q - p) - (δ * (1 - t')) • u = 0 := by
      rw [← hid, hzz, sub_self]
    rw [htt, zero_smul, zero_sub, neg_eq_zero] at hsub
    rcases smul_eq_zero.mp hsub with h | h
    · have h1 : 1 - t' = 0 := by
        rcases mul_eq_zero.mp h with h2 | h2
        · exact absurd h2 hδpos.ne'
        · exact h2
      linarith
    · exact hu_ne h
  exact hne (hsub hz_mem hz'_mem)

lemma dim_faceOf_le_one_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (i : Fin n) (hai : c i ≠ 0) :
    dim (faceOf c e {i}) ≤ 1 := by
  classical
  set K : Set (EuclideanSpace ℝ (Fin 2)) := faceOf c e {i} with hK
  set F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    (innerSL ℝ (c i) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) with hF
  have hFapply : ∀ x, F x = ⟪c i, x⟫ := by
    intro x
    rw [hF]
    exact innerSL_apply_apply ℝ (c i) x
  have hdir : (affineSpan ℝ K).direction ≤ LinearMap.ker F := by
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    have hx' : ⟪c i, x⟫ = e i := hx.2 i (Finset.mem_singleton_self i)
    have hy' : ⟪c i, y⟫ = e i := hy.2 i (Finset.mem_singleton_self i)
    change F (x -ᵥ y) = 0
    rw [hFapply, vsub_eq_sub, inner_sub_right, hx', hy', sub_self]
  have hker : Module.finrank ℝ (LinearMap.ker F) = 1 := by
    have hsurj : Function.Surjective F := by
      intro t
      refine ⟨(t / ‖c i‖ ^ 2) • c i, ?_⟩
      rw [hFapply, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcpos : ‖c i‖ ≠ 0 := norm_ne_zero_iff.mpr hai
      have hpos : ‖c i‖ ^ 2 ≠ 0 := pow_ne_zero 2 hcpos
      field_simp
    have hrank := LinearMap.finrank_range_add_finrank_ker F
    have hrange : LinearMap.range F = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top] at hrank
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    rw [hE, hR] at hrank
    omega
  calc dim (faceOf c e {i}) = Module.finrank ℝ (affineSpan ℝ K).direction := rfl
    _ ≤ Module.finrank ℝ (LinearMap.ker F) := Submodule.finrank_mono hdir
    _ = 1 := hker

lemma dim_faceOf_ge_one_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (i : Fin n) : 1 ≤ dim (faceOf c e {i}) := by
  by_contra hlt
  have h0 : dim (faceOf c e {i}) = 0 := by omega
  haveI : Module.Finite ℝ (EuclideanSpace ℝ (Fin 2)) := inferInstance
  have h0' : Module.finrank ℝ (affineSpan ℝ (faceOf c e {i})).direction = 0 := h0
  have hdir : (affineSpan ℝ (faceOf c e {i})).direction = ⊥ :=
    (Submodule.finrank_eq_zero).mp h0'
  rw [direction_affineSpan] at hdir
  have hsub : (faceOf c e {i}).Subsingleton := by
    rw [← vectorSpan_eq_bot_iff_subsingleton ℝ]
    exact hdir
  exact faceOf_not_subsingleton_aux c e hf i hsub

/-- **Each row of a 2-dimensional facet presentation cuts out a 1-dimensional face.** -/
theorem dim_faceOf_eq_one_aux {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : IsFacetPresentation c e) (i : Fin n) :
    dim (faceOf c e {i}) = 1 :=
  le_antisymm (dim_faceOf_le_one_aux c e i (row_normal_ne_zero_aux c e hf i))
    (dim_faceOf_ge_one_aux c e hf i)

end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Each row of a 2-dimensional facet presentation cuts out an edge.**  For a facet
presentation `c, e` in `ℝ²`, the set where any row `i` is tight is a `1`-dimensional face
(an edge): it contains two distinct points and its affine hull has dimension at most one. -/
theorem solution {n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin 2)) (e : Fin n → ℝ)
    (hf : KleeWalkup67.FiveStep.IsFacetPresentation c e) (i : Fin n) :
    KleeWalkup67.FiveStep.dim (KleeWalkup67.FiveStep.faceOf c e {i}) = 1 :=
  dim_faceOf_eq_one_aux c e hf i