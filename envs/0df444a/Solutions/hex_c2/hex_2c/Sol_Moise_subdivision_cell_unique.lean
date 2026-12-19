-- Prove2me | solution 1 for Moise.subdivision_cell_unique
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T15:10:34.019024+00:00
-- url     : https://prove2.me/submissions/629bcf1b-ee48-4ee9-9bf9-59c0e9bf3747

import Mathlib
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Definitions.hex_80.hex_0c.Def_Moise_Ch0_Ch1_Extra
import Definitions.hex_2e.hex_d8.Def_Moise_Surfaces
import Mathlib.Analysis.Convex.Intrinsic
set_option autoImplicit false
open Set
set_option linter.all false

namespace M1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- the affine basis of the span of a simplex -/
noncomputable def sbasis (S : Finset E) [Nonempty (affineSpan ℝ (convexHull ℝ (S : Set E)))]
    (hS : AffineIndependent ℝ (fun v : S => (v : E))) :
    AffineBasis S ℝ (affineSpan ℝ (convexHull ℝ (S : Set E))) where
  toFun := fun i => ⟨i, subset_affineSpan ℝ _ (subset_convexHull ℝ _ i.2)⟩
  ind' := AffineIndependent.of_comp (affineSpan ℝ (convexHull ℝ (S : Set E))).subtype hS
  tot' := by
    set A := affineSpan ℝ (convexHull ℝ (S : Set E)) with hA
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    have hx' : x ∈ affineSpan ℝ (S : Set E) := by rwa [affineSpan_convexHull] at hx
    have key : ∃ h : x ∈ A, (⟨x, h⟩ : A) ∈ affineSpan ℝ
        (range (fun i : S => (⟨i, subset_affineSpan ℝ _ (subset_convexHull ℝ _ i.2)⟩ : A))) := by
      refine affineSpan_induction hx' (p := fun y => ∃ h : y ∈ A, (⟨y, h⟩ : A) ∈ affineSpan ℝ
        (range (fun i : S => (⟨i, subset_affineSpan ℝ _ (subset_convexHull ℝ _ i.2)⟩ : A)))) ?_ ?_
      · intro y hy
        exact ⟨subset_affineSpan ℝ _ (subset_convexHull ℝ _ hy),
          subset_affineSpan ℝ _ ⟨⟨y, hy⟩, rfl⟩⟩
      · intro c u v w ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ⟨hw1, hw2⟩
        refine ⟨AffineSubspace.smul_vsub_vadd_mem _ _ hu1 hv1 hw1, ?_⟩
        exact AffineSubspace.smul_vsub_vadd_mem _ c hu2 hv2 hw2
    exact key.2


section coords
variable (S : Finset E) [Nonempty (affineSpan ℝ (convexHull ℝ (S : Set E)))]
  (hS : AffineIndependent ℝ (fun v : S => (v : E)))

theorem coe_eq_sum (y : affineSpan ℝ (convexHull ℝ (S : Set E))) :
    (y : E) = ∑ i : S, (sbasis S hS).coord i y • (i : E) := by
  have h := (sbasis S hS).affineCombination_coord_eq_self y
  have h2 := congrArg (fun z : affineSpan ℝ (convexHull ℝ (S : Set E)) => (z : E)) h
  rw [← h2]
  have := Finset.map_affineCombination (k := ℝ) (Finset.univ : Finset S) (sbasis S hS)
    (fun i => (sbasis S hS).coord i y) (by simpa using (sbasis S hS).sum_coord_apply_eq_one y)
    (affineSpan ℝ (convexHull ℝ (S : Set E))).subtype
  rw [AffineSubspace.subtype_apply] at this
  rw [this]
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    (by simpa using (sbasis S hS).sum_coord_apply_eq_one y)]
  rfl

theorem comb_coe (W : S → ℝ) (hW : ∑ i, W i = 1) :
    ((Finset.univ.affineCombination ℝ (sbasis S hS) W : affineSpan ℝ (convexHull ℝ (S : Set E))) : E)
      = ∑ i : S, W i • (i : E) := by
  have := Finset.map_affineCombination (k := ℝ) (Finset.univ : Finset S) (sbasis S hS) W hW
    (affineSpan ℝ (convexHull ℝ (S : Set E))).subtype
  rw [AffineSubspace.subtype_apply] at this
  rw [this, Finset.affineCombination_eq_linear_combination _ _ _ hW]
  rfl

theorem coord_comb (W : S → ℝ) (hW : ∑ i, W i = 1) (i : S) :
    (sbasis S hS).coord i (Finset.univ.affineCombination ℝ (sbasis S hS) W) = W i :=
  (sbasis S hS).coord_apply_combination_of_mem (Finset.mem_univ i) hW

theorem mem_hull_iff (y : affineSpan ℝ (convexHull ℝ (S : Set E))) :
    (y : E) ∈ convexHull ℝ (S : Set E) ↔ ∀ i, 0 ≤ (sbasis S hS).coord i y := by
  constructor
  · intro hy
    obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hy
    have hW : ∑ i : S, w i = 1 := by rw [Finset.sum_coe_sort S w]; exact hw1
    have : y = Finset.univ.affineCombination ℝ (sbasis S hS) (fun i : S => w i) := by
      apply Subtype.ext
      rw [comb_coe S hS _ hW, ← hw2, Finset.sum_coe_sort S (fun v => w v • v)]
    intro i
    rw [this, coord_comb S hS _ hW]
    exact hw0 _ i.2
  · intro h
    rw [coe_eq_sum S hS y]
    refine (convex_convexHull ℝ (S : Set E)).sum_mem (fun i _ => h i) ?_ ?_
    · simpa using (sbasis S hS).sum_coord_apply_eq_one y
    · intro i _
      exact subset_convexHull ℝ _ i.2

theorem interior_pre :
    interior (((↑) : affineSpan ℝ (convexHull ℝ (S : Set E)) → E) ⁻¹' convexHull ℝ (S : Set E))
      = {y | ∀ i, 0 < (sbasis S hS).coord i y} := by
  have hC : (((↑) : affineSpan ℝ (convexHull ℝ (S : Set E)) → E) ⁻¹' convexHull ℝ (S : Set E))
      = ⋂ i : S, ((sbasis S hS).coord i) ⁻¹' Ici 0 := by
    ext y
    simp only [mem_preimage, mem_iInter, mem_Ici]
    exact mem_hull_iff S hS y
  rcases subsingleton_or_nontrivial S with h | h
  · have h1 : ∀ (i : S) (y : affineSpan ℝ (convexHull ℝ (S : Set E))),
        (sbasis S hS).coord i y = 1 := by
      intro i y
      have := (sbasis S hS).coe_coord_of_subsingleton_eq_one i
      simpa using congrFun this y
    have e1 : (((↑) : affineSpan ℝ (convexHull ℝ (S : Set E)) → E) ⁻¹' convexHull ℝ (S : Set E))
        = univ := by
      rw [hC]; ext y; simp [h1]
    have e2 : {y : affineSpan ℝ (convexHull ℝ (S : Set E)) | ∀ i, 0 < (sbasis S hS).coord i y}
        = univ := by
      ext y; simp [h1]
    rw [e1, e2, interior_univ]
  · rw [hC, interior_iInter_of_finite]
    ext y
    simp only [mem_iInter, mem_setOf_eq]
    refine forall_congr' fun i => ?_
    rw [← IsOpenMap.preimage_interior_eq_interior_preimage
      (isOpenMap_barycentric_coord (sbasis S hS) i) (continuous_barycentric_coord (sbasis S hS) i),
      interior_Ici]
    rfl

end coords


theorem relint_hull_iff (S : Finset E) (hne : S.Nonempty)
    (hS : AffineIndependent ℝ (fun v : S => (v : E))) (x : E) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (S : Set E)) ↔
      ∃ w : E → ℝ, (∀ v ∈ S, 0 < w v) ∧ ∑ v ∈ S, w v = 1 ∧ ∑ v ∈ S, w v • v = x := by
  classical
  haveI : Nonempty (affineSpan ℝ (convexHull ℝ (S : Set E))) := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨⟨v, subset_affineSpan ℝ _ (subset_convexHull ℝ _ hv)⟩⟩
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [interior_pre S hS] at hy
    refine ⟨fun v => if h : v ∈ S then (sbasis S hS).coord ⟨v, h⟩ y else 0, ?_, ?_, ?_⟩
    · intro v hv
      simp only [dif_pos hv]
      exact hy ⟨v, hv⟩
    · rw [← Finset.sum_coe_sort S]
      simpa using (sbasis S hS).sum_coord_apply_eq_one y
    · rw [← Finset.sum_coe_sort S, coe_eq_sum S hS y]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
  · rintro ⟨w, hw0, hw1, hw2⟩
    have hW : ∑ i : S, w i = 1 := by rw [Finset.sum_coe_sort S w]; exact hw1
    refine ⟨Finset.univ.affineCombination ℝ (sbasis S hS) (fun i : S => w i), ?_, ?_⟩
    · rw [interior_pre S hS]
      intro i
      rw [coord_comb S hS _ hW]
      exact hw0 _ i.2
    · rw [comb_coe S hS _ hW, ← hw2, Finset.sum_coe_sort S (fun v => w v • v)]

end M1

namespace M1
open Moise

theorem relint_simplex (n : ℕ) (σ : Simplex n) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ intrinsicInterior ℝ σ.carrier ↔
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, (∀ v ∈ σ.vertices, 0 < w v) ∧
        ∑ v ∈ σ.vertices, w v = 1 ∧ ∑ v ∈ σ.vertices, w v • v = x :=
  relint_hull_iff σ.vertices σ.nonempty σ.affineIndep x

theorem wuniq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Finset E)
    (hS : AffineIndependent ℝ (fun v : S => (v : E))) (w w' : E → ℝ)
    (h1 : ∑ v ∈ S, w v = 1) (h1' : ∑ v ∈ S, w' v = 1)
    (h2 : ∑ v ∈ S, w v • v = ∑ v ∈ S, w' v • v) : ∀ v ∈ S, w v = w' v := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hS
  have hs : ∀ f : E → ℝ, ∑ i : S, f i = ∑ v ∈ S, f v := fun f => Finset.sum_coe_sort S f
  have := hS (fun i : S => w i) (fun i : S => w' i) (by rw [hs w]; exact h1)
    (by rw [hs w']; exact h1') (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ (by rw [hs w]; exact h1),
        Finset.affineCombination_eq_linear_combination _ _ _ (by rw [hs w']; exact h1'),
        Finset.sum_coe_sort S (fun v => w v • v), Finset.sum_coe_sort S (fun v => w' v • v)]
      exact h2)
  intro v hv
  exact congrFun this ⟨v, hv⟩

theorem face_mem_of_relint {n : ℕ} (ρ σ : Simplex n) (hsub : ρ.vertices ⊆ σ.vertices)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ intrinsicInterior ℝ σ.carrier)
    (hxρ : x ∈ ρ.carrier) : σ.vertices ⊆ ρ.vertices := by
  classical
  obtain ⟨w, hw0, hw1, hw2⟩ := (relint_simplex n σ x).1 hx
  obtain ⟨a, ha0, ha1, ha2⟩ := Finset.mem_convexHull'.1 hxρ
  let a' : EuclideanSpace ℝ (Fin n) → ℝ := fun v => if v ∈ ρ.vertices then a v else 0
  have hz : ∀ v ∈ σ.vertices, v ∉ ρ.vertices → a' v = 0 := by
    intro v _ hv; simp [a', hv]
  have hz2 : ∀ v ∈ σ.vertices, v ∉ ρ.vertices → a' v • v = 0 := by
    intro v hv hv'; simp [hz v hv hv']
  have e1 : ∑ v ∈ σ.vertices, a' v = 1 := by
    rw [← Finset.sum_subset hsub hz, ← ha1]
    exact Finset.sum_congr rfl fun v hv => by simp [a', hv]
  have e2 : ∑ v ∈ σ.vertices, a' v • v = x := by
    rw [← Finset.sum_subset hsub hz2, ← ha2]
    exact Finset.sum_congr rfl fun v hv => by simp [a', hv]
  have := wuniq σ.vertices σ.affineIndep w a' hw1 e1 (by rw [hw2, e2])
  intro v hv
  by_contra hnot
  have := this v hv
  have := hw0 v hv
  have := hz v hv hnot
  linarith

end M1

namespace M1
open Moise

noncomputable def subSimplex {n : ℕ} (σ : Simplex n) (s : Finset (EuclideanSpace ℝ (Fin n)))
    (hs : s ⊆ σ.vertices) (hne : s.Nonempty) : Simplex n where
  vertices := s
  nonempty := hne
  affineIndep := by
    have := σ.affineIndep.comp_embedding
      (⟨fun i : s => (⟨i.1, hs i.2⟩ : σ.vertices), fun a b h => Subtype.ext (by simpa using h)⟩ :
        s ↪ σ.vertices)
    exact this

theorem exists_face {n : ℕ} (τ σ0 : Simplex n) (hτ : τ.carrier ⊆ σ0.carrier) :
    ∃ ρ : Simplex n, ρ.vertices ⊆ σ0.vertices ∧
      intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ ρ.carrier := by
  classical
  have hc : ∀ u : EuclideanSpace ℝ (Fin n), ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
      u ∈ τ.vertices → ((∀ v ∈ σ0.vertices, 0 ≤ c v) ∧ ∑ v ∈ σ0.vertices, c v = 1 ∧
        ∑ v ∈ σ0.vertices, c v • v = u) := by
    intro u
    by_cases hu : u ∈ τ.vertices
    · have : u ∈ convexHull ℝ (σ0.vertices : Set (EuclideanSpace ℝ (Fin n))) :=
        hτ (subset_convexHull ℝ _ hu)
      obtain ⟨c, h1, h2, h3⟩ := Finset.mem_convexHull'.1 this
      exact ⟨c, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hu⟩
  choose c hc using hc
  let Pos := σ0.vertices.filter (fun v => ∃ u ∈ τ.vertices, 0 < c u v)
  have hPosne : Pos.Nonempty := by
    obtain ⟨u0, hu0⟩ := τ.nonempty
    obtain ⟨_, h1, _⟩ := hc u0 hu0
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : ∀ v ∈ σ0.vertices, c u0 v ≤ 0 := by
      intro v hv
      by_contra hlt
      push Not at hlt
      have : v ∈ Pos := Finset.mem_filter.2 ⟨hv, u0, hu0, hlt⟩
      rw [hne] at this; simp at this
    have := Finset.sum_nonpos this
    linarith
  have hPossub : Pos ⊆ σ0.vertices := Finset.filter_subset _ _
  refine ⟨subSimplex σ0 Pos hPossub hPosne, hPossub, ?_⟩
  intro y hy
  obtain ⟨s, hs0, hs1, hs2⟩ := (relint_simplex n τ y).1 hy
  rw [relint_simplex]
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ∑ u ∈ τ.vertices, s u * c u v
  have hg0 : ∀ v ∈ σ0.vertices, 0 ≤ g v := fun v hv =>
    Finset.sum_nonneg fun u hu => mul_nonneg (hs0 u hu).le ((hc u hu).1 v hv)
  have hgz : ∀ v ∈ σ0.vertices, v ∉ Pos → g v = 0 := by
    intro v hv hvP
    refine Finset.sum_eq_zero fun u hu => ?_
    have : c u v ≤ 0 := by
      by_contra hlt; push Not at hlt
      exact hvP (Finset.mem_filter.2 ⟨hv, u, hu, hlt⟩)
    have : c u v = 0 := le_antisymm this ((hc u hu).1 v hv)
    simp [this]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hv1, u, hu, hcu⟩ := Finset.mem_filter.1 hv
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun u => s u * c u v)
      (fun u hu => mul_nonneg (hs0 u hu).le ((hc u hu).1 v hv1)) hu)
    exact mul_pos (hs0 u hu) hcu
  · show ∑ v ∈ subSimplex σ0 Pos hPossub hPosne |>.vertices, g v = 1
    show ∑ v ∈ Pos, g v = 1
    rw [Finset.sum_subset hPossub (fun v hv hvP => hgz v hv hvP)]
    show ∑ v ∈ σ0.vertices, ∑ u ∈ τ.vertices, s u * c u v = 1
    rw [Finset.sum_comm]
    rw [← hs1]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [← Finset.mul_sum, (hc u hu).2.1, mul_one]
  · show ∑ v ∈ Pos, g v • v = y
    rw [Finset.sum_subset hPossub (fun v hv hvP => by simp [hgz v hv hvP])]
    show ∑ v ∈ σ0.vertices, (∑ u ∈ τ.vertices, s u * c u v) • v = y
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm, ← hs2]
    refine Finset.sum_congr rfl fun u hu => ?_
    calc ∑ v ∈ σ0.vertices, (s u * c u v) • v = s u • ∑ v ∈ σ0.vertices, c u v • v := by
          rw [Finset.smul_sum]; simp_rw [mul_smul]
      _ = s u • u := by rw [(hc u hu).2.2]

theorem main {n : ℕ} (K' K : Moise.EuclideanComplex n) (h : K'.IsSubdivision K)
    (τ : Moise.Simplex n) (hτ : τ ∈ K'.simplices) :
    ∃! σ : Moise.Simplex n, σ ∈ K.simplices ∧ intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier := by
  obtain ⟨σ0, hσ0, hτσ0⟩ := h.2 τ hτ
  obtain ⟨ρ, hρsub, hρ⟩ := exists_face τ σ0 hτσ0
  have hρK : ρ ∈ K.simplices := K.face_closed hσ0 hρsub
  have hne : (intrinsicInterior ℝ τ.carrier).Nonempty :=
    Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      (by obtain ⟨v, hv⟩ := τ.nonempty; exact ⟨v, subset_convexHull ℝ _ hv⟩)
  obtain ⟨x, hx⟩ := hne
  have key : ∀ σ : Simplex n, σ ∈ K.simplices →
      intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier → σ.vertices = ρ.vertices := by
    intro σ hσK hσ
    have hxσ := hσ hx
    have hxρ := hρ hx
    obtain ⟨κ, hκK, hκσ, hκρ, hκc⟩ := K.inter_face hσK hρK
      ⟨x, intrinsicInterior_subset hxσ, intrinsicInterior_subset hxρ⟩
    have hxκ : x ∈ κ.carrier := by
      rw [hκc]; exact ⟨intrinsicInterior_subset hxσ, intrinsicInterior_subset hxρ⟩
    have h1 := face_mem_of_relint κ σ hκσ x hxσ hxκ
    have h2 := face_mem_of_relint κ ρ hκρ x hxρ hxκ
    exact Finset.Subset.antisymm (h1.trans hκρ) (h2.trans hκσ)
  refine ⟨ρ, ⟨hρK, hρ⟩, ?_⟩
  rintro σ ⟨hσK, hσ⟩
  have := key σ hσK hσ
  obtain ⟨v1, _, _⟩ := σ
  obtain ⟨v2, _, _⟩ := ρ
  simp only at this
  subst this
  rfl

end M1

theorem solution {n : ℕ} (K' K : Moise.EuclideanComplex n) (h : K'.IsSubdivision K)
    (τ : Moise.Simplex n) (hτ : τ ∈ K'.simplices) :
    ∃! σ : Moise.Simplex n, σ ∈ K.simplices ∧ intrinsicInterior ℝ τ.carrier ⊆ intrinsicInterior ℝ σ.carrier :=
  M1.main K' K h τ hτ
