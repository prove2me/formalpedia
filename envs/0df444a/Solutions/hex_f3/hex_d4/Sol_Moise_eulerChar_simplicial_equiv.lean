-- Prove2me | solution 1 for Moise.eulerChar_simplicial_equiv
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:57:41.218637+00:00
-- url     : https://prove2.me/submissions/e8e16c27-cef9-434e-9080-a77ef3880b44

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
import Mathlib
set_option autoImplicit false
open Moise

namespace EC3
open Classical

noncomputable def ext {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  if h : x ∈ K₁.polyhedron then (f ⟨x, h⟩).1 else 0

lemma ext_def {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K₁.polyhedron) : ext K₁ K₂ f x = (f ⟨x, hx⟩).1 := by
  unfold ext; rw [dif_pos hx]

lemma ext_inj {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K₁.polyhedron) (hy : y ∈ K₁.polyhedron) (h : ext K₁ K₂ f x = ext K₁ K₂ f y) : x = y := by
  rw [ext_def K₁ K₂ f hx, ext_def K₁ K₂ f hy] at h
  have := f.injective (Subtype.ext h)
  simpa using congrArg Subtype.val this

lemma ext_mem {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K₁.polyhedron) : ext K₁ K₂ f x ∈ K₂.polyhedron := by
  rw [ext_def K₁ K₂ f hx]; exact (f ⟨x, hx⟩).2

lemma ext_symm {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K₁.polyhedron) : ext K₂ K₁ f.symm (ext K₁ K₂ f x) = x := by
  have h2 := ext_mem K₁ K₂ f hx
  have h3 := ext_def K₁ K₂ f hx
  have h4 : ext K₂ K₁ f.symm (ext K₁ K₂ f x) = (f.symm ⟨ext K₁ K₂ f x, h2⟩).1 := ext_def K₂ K₁ f.symm h2
  rw [h4]
  have : (⟨ext K₁ K₂ f x, h2⟩ : K₂.polyhedron) = f ⟨x, hx⟩ := Subtype.ext h3
  rw [this]; simp

lemma vert_mem {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n} (hσ : σ ∈ K.simplices)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ σ.vertices) : v ∈ K.polyhedron := by
  refine Set.mem_iUnion₂.2 ⟨σ, hσ, ?_⟩
  exact subset_convexHull ℝ _ hv

lemma fwd {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) (hf : IsSimplicialMap K₁ K₂ f)
    {σ : Simplex n} (hσ : σ ∈ K₁.simplices) :
    ∃ τ ∈ K₂.simplices, τ.vertices = σ.vertices.image (ext K₁ K₂ f) := by
  obtain ⟨τ, hτ, A, hA, hAf⟩ := hf σ hσ
  have key : ∀ v ∈ σ.vertices, ext K₁ K₂ f v = A v := by
    intro v hv
    have hvp := vert_mem K₁ hσ hv
    have := hAf ⟨v, hvp⟩ (subset_convexHull ℝ _ hv)
    rw [ext_def K₁ K₂ f hvp]; exact this
  have hsub : σ.vertices.image (ext K₁ K₂ f) ⊆ τ.vertices := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    rw [key v hv]; exact hA v hv
  let τ' : Simplex m :=
    { vertices := σ.vertices.image (ext K₁ K₂ f)
      nonempty := σ.nonempty.image _
      affineIndep := by
        have h : AffineIndependent ℝ (fun x : (τ.vertices : Set (EuclideanSpace ℝ (Fin m))) =>
            (x : EuclideanSpace ℝ (Fin m))) := τ.affineIndep
        exact AffineIndependent.mono (k := ℝ) h (Finset.coe_subset.2 hsub) }
  exact ⟨τ', K₂.face_closed hτ hsub, rfl⟩


lemma card_le {n : ℕ} (σ : Simplex n) : σ.vertices.card ≤ n + 1 := by
  have := σ.affineIndep.card_le_finrank_succ
  rw [Fintype.card_coe] at this
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range fun v : σ.vertices => (v : EuclideanSpace ℝ (Fin n))))
  simp only [finrank_euclideanSpace_fin, Fintype.card_coe] at this h2
  omega

lemma dim_eq {n : ℕ} (σ : Simplex n) : σ.dim + 1 = σ.vertices.card := by
  have := σ.nonempty.card_pos
  unfold Simplex.dim; omega

lemma vert_inj {n : ℕ} : Function.Injective (Simplex.vertices : Simplex n → Finset _) := by
  intro a b h
  cases a; cases b; simp at h; subst h; rfl

def V {n : ℕ} (K : EuclideanComplex n) (d : ℕ) : Set (Finset (EuclideanSpace ℝ (Fin n))) :=
  {S | ∃ σ ∈ K.simplices, σ.vertices = S ∧ σ.dim = d}

lemma ncard_V {n : ℕ} (K : EuclideanComplex n) (d : ℕ) :
    {σ ∈ K.simplices | σ.dim = d}.ncard = (V K d).ncard := by
  have : V K d = Simplex.vertices '' {σ ∈ K.simplices | σ.dim = d} := by
    ext S
    simp only [V, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ⟨σ, h, e, d⟩; exact ⟨σ, ⟨h, d⟩, e⟩
    · rintro ⟨σ, ⟨h, d⟩, e⟩; exact ⟨σ, h, e, d⟩
  rw [this, Set.ncard_image_of_injective _ vert_inj]

lemma img_id {α : Type*} [DecidableEq α] (s : Finset α) (g : α → α) (h : ∀ x ∈ s, g x = x) : s.image g = s := by
  rw [Finset.image_congr (g := id) h]; simp

lemma sub1 {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) (hf : IsSimplicialMap K₁ K₂ f) (d : ℕ) :
    (fun S => S.image (ext K₁ K₂ f)) '' V K₁ d ⊆ V K₂ d := by
  rintro _ ⟨_, ⟨σ, hσ, rfl, hd⟩, rfl⟩
  obtain ⟨τ, hτ, hv⟩ := fwd K₁ K₂ f hf hσ
  refine ⟨τ, hτ, hv, ?_⟩
  have hc : (σ.vertices.image (ext K₁ K₂ f)).card = σ.vertices.card :=
    Finset.card_image_of_injOn (fun x hx y hy h =>
      ext_inj K₁ K₂ f (vert_mem K₁ hσ hx) (vert_mem K₁ hσ hy) h)
  have h1 := dim_eq τ
  have h2 := dim_eq σ
  rw [hv, hc] at h1
  omega

lemma main_eq {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (f : K₁.polyhedron ≃ₜ K₂.polyhedron) (hf : IsSimplicialMap K₁ K₂ f)
    (hg : IsSimplicialMap K₂ K₁ f.symm) (d : ℕ) :
    (V K₁ d).ncard = (V K₂ d).ncard := by
  have hinj : Set.InjOn (fun S => S.image (ext K₁ K₂ f)) (V K₁ d) := by
    rintro _ ⟨σ, hσ, rfl, _⟩ _ ⟨σ', hσ', rfl, _⟩ h
    have h' := congrArg (fun S => S.image (ext K₂ K₁ f.symm)) h
    simp only [Finset.image_image] at h'
    have e1 := img_id σ.vertices (ext K₂ K₁ f.symm ∘ ext K₁ K₂ f)
      (fun x hx => ext_symm K₁ K₂ f (vert_mem K₁ hσ hx))
    have e2 := img_id σ'.vertices (ext K₂ K₁ f.symm ∘ ext K₁ K₂ f)
      (fun x hx => ext_symm K₁ K₂ f (vert_mem K₁ hσ' hx))
    have h'' := h'
    rw [e1, e2] at h''
    simpa using h''
  rw [← Set.ncard_image_of_injOn hinj]
  congr 1
  refine Set.Subset.antisymm (sub1 K₁ K₂ f hf d) ?_
  rintro _ ⟨τ, hτ, rfl, hd⟩
  obtain ⟨σ, hσ, hv⟩ := fwd K₂ K₁ f.symm hg hτ
  have hc : (τ.vertices.image (ext K₂ K₁ f.symm)).card = τ.vertices.card :=
    Finset.card_image_of_injOn (fun x hx y hy h =>
      ext_inj K₂ K₁ f.symm (vert_mem K₂ hτ hx) (vert_mem K₂ hτ hy) h)
  have h1 := dim_eq τ
  have h2 := dim_eq σ
  rw [hv, hc] at h2
  refine ⟨σ.vertices, ⟨σ, hσ, rfl, by omega⟩, ?_⟩
  simp only [hv, Finset.image_image]
  exact img_id _ _ (fun x hx => ext_symm K₂ K₁ f.symm (vert_mem K₂ hτ hx))

lemma V_empty {n : ℕ} (K : EuclideanComplex n) (d : ℕ) (hd : n + 1 ≤ d) : V K d = ∅ := by
  ext S
  simp only [V, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨σ, _, rfl, h⟩
  have := card_le σ
  have := dim_eq σ
  omega


theorem main {n m : ℕ} (K₁ : EuclideanComplex n) (K₂ : EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite) (f : K₁.polyhedron ≃ₜ K₂.polyhedron)
    (hf : IsSimplicialMap K₁ K₂ f) (hg : IsSimplicialMap K₂ K₁ f.symm) :
    eulerChar K₁ = eulerChar K₂ := by
  have hc : ∀ d, {σ ∈ K₁.simplices | σ.dim = d}.ncard = {σ ∈ K₂.simplices | σ.dim = d}.ncard := by
    intro d
    rw [ncard_V, ncard_V]; exact main_eq K₁ K₂ f hf hg d
  have key : ∀ (k : ℕ) (K : EuclideanComplex k) (N : ℕ), k + 1 ≤ N →
      eulerChar K = ∑ d ∈ Finset.range N, ((-1 : ℤ) ^ d) * (({σ ∈ K.simplices | σ.dim = d}.ncard : ℕ) : ℤ) := by
    intro k K N hN
    unfold eulerChar
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x hx hx'
      simp at hx hx'
      have : {σ ∈ K.simplices | σ.dim = x} = ∅ := by
        have := V_empty K x (by omega)
        ext σ
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hσ hd
        have : σ.vertices ∈ V K x := ⟨σ, hσ, rfl, hd⟩
        simp_all
      rw [this]; simp
  rw [key n K₁ (n + m + 1) (by omega), key m K₂ (n + m + 1) (by omega)]
  exact Finset.sum_congr rfl (fun d _ => by rw [hc d])

end EC3

theorem solution {n m : ℕ} (K₁ : Moise.EuclideanComplex n) (K₂ : Moise.EuclideanComplex m)
    (h₁ : K₁.IsFinite) (h₂ : K₂.IsFinite) (f : K₁.polyhedron ≃ₜ K₂.polyhedron)
    (hf : Moise.IsSimplicialMap K₁ K₂ f) (hg : Moise.IsSimplicialMap K₂ K₁ f.symm) :
    Moise.eulerChar K₁ = Moise.eulerChar K₂ := EC3.main K₁ K₂ h₁ h₂ f hf hg
