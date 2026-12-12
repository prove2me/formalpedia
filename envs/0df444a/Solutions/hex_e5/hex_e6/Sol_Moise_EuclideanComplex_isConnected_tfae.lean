-- Prove2me | solution 1 for Moise.EuclideanComplex.isConnected_tfae
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:43:17.279819+00:00
-- url     : https://prove2.me/submissions/d0c7a61b-bcad-40e7-bc24-52655a8e5c83

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.TFAE
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra

open Moise

private theorem carrier_nonempty {n : ℕ} (σ : Simplex n) : σ.carrier.Nonempty := by
  obtain ⟨x, hx⟩ := σ.nonempty
  exact ⟨x, subset_convexHull ℝ _ hx⟩

private theorem carrier_subset_of_face {n : ℕ} {τ σ : Simplex n}
    (h : τ.IsFace σ) : τ.carrier ⊆ σ.carrier :=
  convexHull_mono h

private theorem mem_polyhedron {n : ℕ} {K : EuclideanComplex n}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ K.polyhedron ↔ ∃ σ ∈ K.simplices, x ∈ σ.carrier := by
  simp only [EuclideanComplex.polyhedron, Set.mem_iUnion, exists_prop]

private theorem polyhedron_nonempty_iff {n : ℕ} (K : EuclideanComplex n) :
    K.polyhedron.Nonempty ↔ K.simplices.Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ, _⟩ := mem_polyhedron.mp hx
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨x, hx⟩ := carrier_nonempty σ
    exact ⟨x, mem_polyhedron.mpr ⟨σ, hσ, hx⟩⟩

private theorem polyhedron_closed {n : ℕ} (K : EuclideanComplex n) :
    IsClosed K.polyhedron := by
  unfold EuclideanComplex.polyhedron
  rw [← Set.iUnion_subtype (fun σ => σ ∈ K.simplices) (fun σ => σ.1.carrier)]
  exact K.locallyFinite.isClosed_iUnion fun σ => σ.1.vertices.finite_toSet.isClosed_convexHull ℝ

/-- A collection of simplices of `K` stable under faces is a subcomplex. -/
private def restrictComplex {n : ℕ} (K : EuclideanComplex n) (p : Simplex n → Prop)
    (hp : ∀ ⦃τ σ⦄, σ ∈ K.simplices → τ.IsFace σ → p σ → p τ) : EuclideanComplex n where
  simplices := {σ ∈ K.simplices | p σ}
  locallyFinite := by
    let f : {σ ∈ K.simplices | p σ} → K.simplices := fun σ => ⟨σ.1, σ.2.1⟩
    apply K.locallyFinite.comp_injective (g := f)
    intro σ τ h
    exact Subtype.ext (congrArg (fun ρ : K.simplices => ρ.1) h)
  face_closed := fun hσ hface => ⟨K.face_closed hσ.1 hface, hp hσ.1 hface hσ.2⟩
  inter_face := by
    intro σ τ hσ hτ hne
    obtain ⟨ρ, hρ, hρσ, hρτ, hinter⟩ := K.inter_face hσ.1 hτ.1 hne
    exact ⟨ρ, ⟨hρ, hp hσ.1 hρσ hσ.2⟩, hρσ, hρτ, hinter⟩

private theorem pathConnected_of_complexConnected {n : ℕ} {K : EuclideanComplex n}
    (hK : K.IsConnected) : IsPathConnected K.polyhedron := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := hK.1
  obtain ⟨x₀, hx₀v⟩ := σ₀.nonempty
  have hx₀ : x₀ ∈ σ₀.carrier := subset_convexHull ℝ _ hx₀v
  let reachable (σ : Simplex n) : Prop := ∀ ⦃x⦄, x ∈ σ.carrier → JoinedIn K.polyhedron x₀ x
  -- A single reachable point in a simplex makes its entire carrier reachable.
  have reachable_of_point {σ : Simplex n} (hσ : σ ∈ K.simplices)
      {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ σ.carrier)
      (hj : JoinedIn K.polyhedron x₀ x) : reachable σ := by
    intro y hy
    have hpath : IsPathConnected σ.carrier :=
      (convex_convexHull ℝ _).isPathConnected (carrier_nonempty σ)
    exact hj.trans ((hpath.joinedIn x hx y hy).mono fun _ hz => mem_polyhedron.mpr ⟨σ, hσ, hz⟩)
  have reachable_face {τ σ : Simplex n} (h : τ.IsFace σ) (hσ : reachable σ) :
      reachable τ := by
    intro x hx
    exact hσ (carrier_subset_of_face h hx)
  have unreachable_face {τ σ : Simplex n} (hσ : σ ∈ K.simplices) (h : τ.IsFace σ)
      (hn : ¬reachable σ) : ¬reachable τ := by
    intro hτ
    obtain ⟨x, hx⟩ := carrier_nonempty τ
    exact hn (reachable_of_point hσ (carrier_subset_of_face h hx) (hτ hx))
  let K₁ := restrictComplex K reachable (fun {_ _} _ h hp => reachable_face h hp)
  let K₂ := restrictComplex K (fun σ => ¬reachable σ) @unreachable_face
  have hcover : K₁.simplices ∪ K₂.simplices = K.simplices := by
    ext σ
    change (σ ∈ K.simplices ∧ reachable σ) ∨
      (σ ∈ K.simplices ∧ ¬reachable σ) ↔ σ ∈ K.simplices
    by_cases h : reachable σ <;> simp [h]
  have hx₀K : x₀ ∈ K.polyhedron := mem_polyhedron.mpr ⟨σ₀, hσ₀, hx₀⟩
  have hK₁ : K₁.simplices.Nonempty :=
    ⟨σ₀, hσ₀, reachable_of_point hσ₀ hx₀ (JoinedIn.refl hx₀K)⟩
  refine ⟨x₀, hx₀K, ?_⟩
  intro x hx
  obtain ⟨σ, hσ, hxσ⟩ := mem_polyhedron.mp hx
  by_cases h : reachable σ
  · exact h hxσ
  · obtain ⟨τ, hτ₁, hτ₂⟩ := hK.2 K₁ K₂ hK₁ ⟨σ, hσ, h⟩ hcover
    exact (hτ₂.2 hτ₁.2).elim

private theorem complexConnected_of_connected {n : ℕ} {K : EuclideanComplex n}
    (hK : IsConnected K.polyhedron) : K.IsConnected := by
  refine ⟨(polyhedron_nonempty_iff K).mp hK.nonempty, ?_⟩
  intro K₁ K₂ h₁ h₂ hcover
  have hunion : K₁.polyhedron ∪ K₂.polyhedron = K.polyhedron := by
    ext x
    simp only [Set.mem_union, mem_polyhedron, ← hcover]
    constructor
    · rintro (⟨σ, hσ, hx⟩ | ⟨σ, hσ, hx⟩)
      · exact ⟨σ, Or.inl hσ, hx⟩
      · exact ⟨σ, Or.inr hσ, hx⟩
    · rintro ⟨σ, hσ | hσ, hx⟩
      · exact Or.inl ⟨σ, hσ, hx⟩
      · exact Or.inr ⟨σ, hσ, hx⟩
  have hne₁ : (K.polyhedron ∩ K₁.polyhedron).Nonempty :=
    ((polyhedron_nonempty_iff K₁).mpr h₁).mono fun _ hx => ⟨hunion ▸ Or.inl hx, hx⟩
  have hne₂ : (K.polyhedron ∩ K₂.polyhedron).Nonempty :=
    ((polyhedron_nonempty_iff K₂).mpr h₂).mono fun _ hx => ⟨hunion ▸ Or.inr hx, hx⟩
  obtain ⟨x, _, hx₁, hx₂⟩ := isPreconnected_closed_iff.mp hK.isPreconnected
    K₁.polyhedron K₂.polyhedron (polyhedron_closed K₁) (polyhedron_closed K₂)
    hunion.ge hne₁ hne₂
  obtain ⟨σ, hσ, hxσ⟩ := mem_polyhedron.mp hx₁
  obtain ⟨τ, hτ, hxτ⟩ := mem_polyhedron.mp hx₂
  obtain ⟨ρ, _, hρσ, hρτ, _⟩ := K.inter_face
    (hcover ▸ Or.inl hσ) (hcover ▸ Or.inr hτ) ⟨x, hxσ, hxτ⟩
  exact ⟨ρ, K₁.face_closed hσ hρσ, K₂.face_closed hτ hρτ⟩

theorem solution {n : ℕ} (K : EuclideanComplex n) :
    List.TFAE
      [K.IsConnected,
       IsPathConnected K.polyhedron,
       _root_.IsConnected K.polyhedron] := by
  tfae_have 1 → 2 := pathConnected_of_complexConnected
  tfae_have 2 → 3 := IsPathConnected.isConnected
  tfae_have 3 → 1 := complexConnected_of_connected
  tfae_finish
