-- Prove2me | solution 1 for MaxEntCont.theorem_5_6_two_of_one
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T23:47:36.758701+00:00
-- url     : https://prove2.me/submissions/1eb3ded1-d636-4e4d-9e9a-48e7ada33326

import Mathlib
import Definitions.hex_e7.hex_fd.Def_TriangleFace
import Definitions.hex_df.hex_e7.Def_MaxEntCont_faceDim

open OAI.CanonicalFace198 MaxEntCont Filter Topology

theorem solution {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (L : Set Y) (hLc : IsCompact L) (hLv : Convex ℝ L)
    (w : Y) (hw : w ∈ L) (ws : ℕ → Y) (hws : ∀ i, ws i ∈ L) (hlim : Tendsto ws atTop (𝓝 w))
    (h1 : ∀ O : Set Y, IsOpen O → (O ∩ minFace L w).Nonempty →
      ∀ᶠ i in atTop, (O ∩ minFace L (ws i)).Nonempty) :
    (faceDim L w : ℕ∞) ≤ Filter.liminf (fun i => (faceDim L (ws i) : ℕ∞)) atTop := by
  classical
  set d : ℕ := faceDim L w
  by_cases hd : d = 0
  · simp [hd]
  have hw_mem : w ∈ minFace L w := Set.mem_sInter.mpr (fun _ hF => hF.2.2)
  set V : Submodule ℝ Y := vectorSpan ℝ (minFace L w)
  have hV_eq : V = Submodule.span ℝ ((fun y => y -ᵥ w) '' minFace L w) :=
    vectorSpan_eq_span_vsub_set_right ℝ hw_mem
  rcases exists_linearIndependent ℝ ((fun y => y -ᵥ w) '' minFace L w) with
    ⟨s, hs_sub, hs_span, hs_li⟩
  have hs_spanV : Submodule.span ℝ s = V := hs_span.trans hV_eq.symm
  let v_in_V : s → V := fun j => ⟨(j : Y), by rw [← hs_spanV]; exact Submodule.subset_span j.2⟩
  have hv_li : LinearIndependent ℝ v_in_V := by
    have hcomp : ((↑) : V → Y) ∘ v_in_V = ((↑) : s → Y) := rfl
    exact LinearIndependent.of_comp V.subtype (by simpa [hcomp] using hs_li)
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v_in_V) := by
    intro u _
    have hu : (u : Y) ∈ Submodule.span ℝ s := by rw [hs_spanV]; exact u.2
    have hmap : Submodule.map V.subtype (Submodule.span ℝ (Set.range v_in_V)) =
        Submodule.span ℝ s := by
      rw [Submodule.map_span]
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range, Submodule.coe_subtype, exists_exists_eq_and]
      exact ⟨fun ⟨j, hj⟩ => hj ▸ j.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
    have hu' : (u : Y) ∈ Submodule.map V.subtype (Submodule.span ℝ (Set.range v_in_V)) := by
      rw [hmap]; exact hu
    rcases hu' with ⟨u', hu', huu'⟩
    have : u' = u := Subtype.ext huu'
    rwa [← this]
  let bV : Module.Basis s ℝ V := Module.Basis.mk hv_li hv_span
  let _ : Fintype s := FiniteDimensional.fintypeBasisIndex bV
  have hcard : Fintype.card s = d := by
    have := Module.finrank_eq_card_basis bV
    exact this.symm
  let e : s ≃ Fin d := Fintype.equivFinOfCardEq hcard
  let bV' : Module.Basis (Fin d) ℝ V := bV.reindex e
  have hy_exists : ∀ j : Fin d, ∃ y ∈ minFace L w, y - w = (bV' j : Y) := by
    intro j
    have hj_mem : (e.symm j : Y) ∈ (fun y => y -ᵥ w) '' minFace L w := hs_sub (e.symm j).2
    rcases hj_mem with ⟨y, hyF, hy_eq⟩
    refine ⟨y, hyF, ?_⟩
    have hb_eq : (bV' j : Y) = (e.symm j : Y) := by
      simp [bV', bV, v_in_V]
    rw [hb_eq]
    simpa [vsub_eq_sub] using hy_eq
  choose y hyF hy_eq using hy_exists
  let proj_V : V →ₗ[ℝ] (Fin d → ℝ) := bV'.equivFun.toLinearMap
  rcases Submodule.exists_isCompl V with ⟨W, hVW⟩
  let proj : Y →ₗ[ℝ] (Fin d → ℝ) := proj_V.comp (Submodule.projectionOnto V W hVW)
  have hproj_y : ∀ j : Fin d, proj (y j - w) = Pi.single j (1 : ℝ) := by
    intro j
    have h1 : Submodule.projectionOnto V W hVW (y j - w) = bV' j := by
      rw [hy_eq j]
      exact Submodule.projectionOnto_apply_left hVW (bV' j)
    simp only [proj, LinearMap.comp_apply, h1, proj_V]
    ext k
    simp [Pi.single_apply, eq_comm]
  let p : Fin (d + 1) → Y := Fin.cons w y
  have hpF : ∀ k : Fin (d + 1), p k ∈ minFace L w := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa [p] using hw_mem
    · intro j; simpa [p] using hyF j
  let Φ : (Fin (d + 1) → Y) → ℝ := fun q =>
    Matrix.det (Matrix.of fun (i j : Fin d) => proj (q j.succ - q 0) i)
  have hΦ_cont : Continuous Φ := by
    have hmat : Continuous (fun q : Fin (d + 1) → Y =>
        Matrix.of fun (i j : Fin d) => proj (q j.succ - q 0) i) := by
      refine continuous_pi (fun i => continuous_pi (fun j => ?_))
      have hproj_cont : Continuous proj := proj.continuous_of_finiteDimensional
      exact (continuous_apply i).comp (hproj_cont.comp ((continuous_apply j.succ).sub (continuous_apply 0)))
    exact continuous_id.matrix_det.comp hmat
  have hΦp : Φ p = 1 := by
    have hmat : (Matrix.of fun (i j : Fin d) => proj (p j.succ - p 0) i) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      change proj (y j - w) i = (1 : Matrix (Fin d) (Fin d) ℝ) i j
      rw [hproj_y j]
      simp [Matrix.one_apply, Pi.single_apply]
    dsimp only [Φ]
    rw [hmat, Matrix.det_one]
  have hopen_ne : IsOpen {q : Fin (d + 1) → Y | Φ q ≠ 0} :=
    isOpen_ne.preimage hΦ_cont
  have hp_mem : p ∈ {q : Fin (d + 1) → Y | Φ q ≠ 0} := by
    simp [hΦp]
  have hnhds : {q : Fin (d + 1) → Y | Φ q ≠ 0} ∈ nhds p := hopen_ne.mem_nhds hp_mem
  rw [nhds_pi, Filter.mem_pi] at hnhds
  rcases hnhds with ⟨I, _, t, ht, ht_sub⟩
  have hO_exists : ∀ k : Fin (d + 1), ∃ O : Set Y, IsOpen O ∧ p k ∈ O ∧ O ⊆ t k := by
    intro k
    rcases mem_nhds_iff.mp (ht k) with ⟨O, hO_sub, hO_open, hpO⟩
    exact ⟨O, hO_open, hpO, hO_sub⟩
  choose O hO_open hpO hO_sub using hO_exists
  have hev_k : ∀ k : Fin (d + 1), ∀ᶠ i in atTop, (O k ∩ minFace L (ws i)).Nonempty := by
    intro k
    exact h1 (O k) (hO_open k) ⟨p k, hpO k, hpF k⟩
  have hev_all : ∀ᶠ i in atTop, ∀ k : Fin (d + 1), (O k ∩ minFace L (ws i)).Nonempty :=
    Filter.eventually_all.mpr hev_k
  have hev_le : ∀ᶠ i in atTop, (d : ℕ∞) ≤ (faceDim L (ws i) : ℕ∞) := by
    refine hev_all.mono (fun i hi => ?_)
    choose q hqO hqF using hi
    have hq_mem : q ∈ Set.pi I t := fun k _ => hO_sub k (hqO k)
    have hdet_ne : Φ q ≠ 0 := ht_sub hq_mem
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => proj (q j.succ - q 0) i
    have hM_inv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet_ne)
    have hcols_li : LinearIndependent ℝ (fun j : Fin d => proj (q j.succ - q 0)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : M.mulVec c = 0 := by
        ext i
        have hi := congrFun hc i
        simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at hi ⊢
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi
      have hc0 : c = 0 := by
        calc
          c = (1 : Matrix (Fin d) (Fin d) ℝ).mulVec c := by simp
          _ = (M⁻¹ * M).mulVec c := by rw [hM_inv]
          _ = M⁻¹.mulVec (M.mulVec c) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hmul, Matrix.mulVec_zero]
      intro j
      exact congrFun hc0 j
    let vecs : Fin d → vectorSpan ℝ (minFace L (ws i)) := fun j =>
      ⟨q j.succ - q 0, by
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (hqF j.succ) (hqF 0)⟩
    have hvecs_li : LinearIndependent ℝ vecs := by
      refine LinearIndependent.of_comp (proj.comp (vectorSpan ℝ (minFace L (ws i))).subtype) ?_
      exact hcols_li
    have hfinrank : d ≤ faceDim L (ws i) := by
      have hcard_le := hvecs_li.fintype_card_le_finrank
      simpa [faceDim] using hcard_le
    exact_mod_cast hfinrank
  exact Filter.le_liminf_of_le (by isBoundedDefault) hev_le
