-- Prove2me | solution 1 for KleeWalkup67.FiveStep.facetsOfFace_eq_faceOf_insert_and_encard
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T00:36:22.562206+00:00
-- url     : https://prove2.me/submissions/7a366021-f38a-45f5-8446-5853cb967139

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_21.hex_02.Def_Hirsch_walk
import Definitions.hex_98.hex_fb.Def_KleeWalkup67_FiveStep_Polyhedra
import Theorems.hex_12.hex_ef.Thm_Hirsch_vertex_tight_rows_span
import Theorems.hex_fd.hex_58.Thm_KleeWalkup67_FiveStep_dim_faceOf_of_subset_tightSet
import Theorems.hex_9a.hex_69.Thm_KleeWalkup67_FiveStep_face_eq_faceOf_tight_rows

open scoped RealInnerProductSpace

namespace KleeWalkup67.FiveStep

lemma convex_Hpoly_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    Convex ℝ (Hirsch.Hpoly a b) := by
  intro x hx y hy s t hs ht hst i
  have h1 : s * ⟪a i, x⟫ ≤ s * b i := mul_le_mul_of_nonneg_left (hx i) hs
  have h2 : t * ⟪a i, y⟫ ≤ t * b i := mul_le_mul_of_nonneg_left (hy i) ht
  have h3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
  have hcalc : ⟪a i, s • x + t • y⟫ = s * ⟪a i, x⟫ + t * ⟪a i, y⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  rw [hcalc]
  linarith

lemma isClosed_Hpoly_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) :
    IsClosed (Hirsch.Hpoly a b) := by
  have hset : Hirsch.Hpoly a b = ⋂ i, {x | ⟪a i, x⟫ ≤ b i} := by
    ext x
    simp [Hirsch.Hpoly, Set.mem_iInter]
  rw [hset]
  exact isClosed_iInter (fun i => isClosed_le (by fun_prop) continuous_const)

lemma convex_faceOf_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : Convex ℝ (faceOf a b I) := by
  intro x hx y hy s t hs ht hst
  refine ⟨convex_Hpoly_gen a b hx.1 hy.1 hs ht hst, ?_⟩
  intro i hi
  rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2 i hi, hy.2 i hi]
  linear_combination (b i) * hst

lemma isClosed_faceOf_gen {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (I : Finset (Fin n)) : IsClosed (faceOf a b I) := by
  have hset : faceOf a b I = Hirsch.Hpoly a b ∩ ⋂ i ∈ I, {x | ⟪a i, x⟫ = b i} := by
    ext x
    simp [faceOf, Set.mem_iInter]
  rw [hset]
  refine IsClosed.inter (isClosed_Hpoly_gen a b) ?_
  exact isClosed_biInter (fun i _ => isClosed_eq (by fun_prop) continuous_const)

/-- The extreme points of a face are extreme points of the polyhedron. -/
lemma extremePoints_faceOf_subset_gen {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (I : Finset (Fin n)) :
    Set.extremePoints ℝ (faceOf a b I) ⊆ Set.extremePoints ℝ (Hirsch.Hpoly a b) := by
  intro x hx
  obtain ⟨hxK, hxext⟩ := hx
  refine ⟨hxK.1, ?_⟩
  intro u hu v hv hopen
  obtain ⟨s, t, hs, ht, hst, hstxt⟩ := hopen
  have hxI : ∀ i ∈ I, ⟪a i, x⟫ = b i := hxK.2
  have htight : ∀ i ∈ I, ⟪a i, u⟫ = b i ∧ ⟪a i, v⟫ = b i := by
    intro i hi
    have hx' : ⟪a i, x⟫ = b i := hxI i hi
    have h1 : ⟪a i, x⟫ = s * ⟪a i, u⟫ + t * ⟪a i, v⟫ := by
      rw [← hstxt, inner_add_right, inner_smul_right, inner_smul_right]
    have hu' : ⟪a i, u⟫ ≤ b i := hu i
    have hv' : ⟪a i, v⟫ ≤ b i := hv i
    rw [hx'] at h1
    have h3 : s * ⟪a i, u⟫ + t * ⟪a i, v⟫ ≤ s * b i + t * b i := by
      have ha := mul_le_mul_of_nonneg_left hu' hs.le
      have hb := mul_le_mul_of_nonneg_left hv' ht.le
      linarith
    have h4 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
    have h5 : s * (b i - ⟪a i, u⟫) + t * (b i - ⟪a i, v⟫) = 0 := by linarith [h1, h4]
    have h6 : 0 ≤ s * (b i - ⟪a i, u⟫) := mul_nonneg hs.le (by linarith)
    have h7 : 0 ≤ t * (b i - ⟪a i, v⟫) := mul_nonneg ht.le (by linarith)
    have h8 : s * (b i - ⟪a i, u⟫) = 0 := by linarith
    have h9 : b i - ⟪a i, u⟫ = 0 := by
      rcases mul_eq_zero.mp h8 with h | h
      · exact absurd h hs.ne'
      · exact h
    have h10 : b i - ⟪a i, v⟫ = 0 := by
      have hsum : t * (b i - ⟪a i, v⟫) = 0 := by linarith
      rcases mul_eq_zero.mp hsum with h | h
      · exact absurd h ht.ne'
      · exact h
    constructor <;> linarith
  have huK : u ∈ faceOf a b I := ⟨hu, fun i hi => (htight i hi).1⟩
  have hvK : v ∈ faceOf a b I := ⟨hv, fun i hi => (htight i hi).2⟩
  exact hxext huK hvK ⟨s, t, hs, ht, hst, hstxt⟩

/-- A nonempty face of a bounded polyhedron contains a vertex of the polyhedron. -/
lemma exists_vertex_of_faceOf {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b)) (J : Finset (Fin n))
    (hne : (faceOf a b J).Nonempty) :
    ∃ v : EuclideanSpace ℝ (Fin d), v ∈ Set.extremePoints ℝ (Hirsch.Hpoly a b) ∧
      v ∈ faceOf a b J := by
  have hbdd : Bornology.IsBounded (faceOf a b J) :=
    hB.subset (fun x hx => hx.1)
  have hcomp : IsCompact (faceOf a b J) := (Metric.isCompact_iff_isClosed_bounded).mpr
    ⟨isClosed_faceOf_gen a b J, hbdd⟩
  have hconv : Convex ℝ (faceOf a b J) := convex_faceOf_gen a b J
  have hEne : (Set.extremePoints ℝ (faceOf a b J)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hcl := closure_convexHull_extremePoints hcomp hconv
    rw [h] at hcl
    simp at hcl
    exact hne.ne_empty hcl.symm
  obtain ⟨v, hv⟩ := hEne
  have hvmem : v ∈ faceOf a b J := (mem_extremePoints.mp hv).1
  exact ⟨v, extremePoints_faceOf_subset_gen a b J hv, hvmem⟩

/-- **Facets of a face are cut out by single extra rows.**  If `I` is the set of rows
tight on a face `Q` of dimension at least one, then the facets of `Q` are exactly the
nonempty `faceOf a b (insert j I)` for rows `j` outside `I`. -/
theorem facetsOfFace_eq_faceOf_insert {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪a i, z⟫ = b i)
    (hd : 1 ≤ dim Q) :
    facetsOfFace a b Q =
      {K | ∃ j : Fin n, j ∉ I ∧ K = faceOf a b (insert j I) ∧ K.Nonempty} := by
  classical
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB hQ
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI' hc'
  have hQfac : Q = faceOf a b I := hQI'
  have hIcard : I.card = d - dim Q := hc'
  have hQle : dim Q ≤ d := by
    have hle : Module.finrank ℝ (affineSpan ℝ Q).direction ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
    simpa [dim] using hle
  ext K
  constructor
  · intro hK
    rw [facetsOfFace] at hK
    obtain ⟨hKface, hKsub, hKdim⟩ := hK
    obtain ⟨JK, hKJK, hJKmem, hJKcard⟩ :=
      face_eq_faceOf_tight_rows a b hS hB hKface
    obtain ⟨hKne, J, hKJ⟩ := hKface
    have hIsub : I ⊆ JK := by
      intro i hi
      rw [hJKmem]
      intro z hz
      exact (hI i).mp hi z (hKsub hz)
    have hKle : dim K ≤ d := by
      have hle : Module.finrank ℝ (affineSpan ℝ K).direction ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      simpa [dim] using hle
    have hJKc : JK.card = I.card + 1 := by
      rw [hJKcard, hIcard]
      omega
    have hinter : I ∩ JK = I := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · intro h; exact h.1
      · intro hx; exact ⟨hx, hIsub hx⟩
    have hcard1 : (JK \ I).card = 1 := by
      rw [Finset.card_sdiff, hinter, hJKc]
      omega
    obtain ⟨j, hjeq⟩ := Finset.card_eq_one.mp hcard1
    have hj : j ∈ JK \ I := by rw [hjeq]; simp
    rw [Finset.mem_sdiff] at hj
    obtain ⟨hjJK, hjI⟩ := hj
    have hJKeq : JK = insert j I := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [Finset.mem_insert]
        by_cases hxI : x ∈ I
        · exact Or.inr hxI
        · left
          have hxmem : x ∈ JK \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
          rw [hjeq] at hxmem
          simpa using hxmem
      · rw [Finset.card_insert_of_notMem hjI, hJKc]
    exact ⟨j, hjI, by rw [hKJK, hJKeq], hKne⟩
  · rintro ⟨j, hjI, hK, hKne⟩
    subst hK
    refine ⟨⟨hKne, insert j I, rfl⟩, ?_, ?_⟩
    · intro z hz
      rw [hQfac]
      refine ⟨hz.1, fun i hi => hz.2 i (Finset.mem_insert_of_mem hi)⟩
    · obtain ⟨v, hvP, hvK⟩ := exists_vertex_of_faceOf a b hB (insert j I) hKne
      have hJK : ∀ i ∈ insert j I, i ∈ TightSet a b v := fun i hi => hvK.2 i hi
      have hdimK := dim_faceOf_of_subset_tightSet a b hS hvP (insert j I) hJK
      have hcard : (insert j I).card = I.card + 1 := by
        rw [Finset.card_insert_of_notMem hjI]
      rw [hIcard] at hcard
      omega


/-- **Facet count of a face is at most the number of rows outside its tight set.** -/
theorem encard_facetsOfFace_le {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : IsSimple a b) (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsFace a b Q)
    (I : Finset (Fin n)) (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (hd : 1 ≤ dim Q) :
    (facetsOfFace a b Q).encard ≤ ((n - I.card : ℕ) : ℕ∞) := by
  classical
  obtain ⟨I', hQI', hI', hc'⟩ := face_eq_faceOf_tight_rows a b hS hB hQ
  have hIeq : I' = I := by
    ext i
    rw [hI' i, hI i]
  rw [hIeq] at hQI' hc'
  rw [facetsOfFace_eq_faceOf_insert a b hS hB hQ I hI hd]
  set g : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun j => faceOf a b (insert j I) with hgdef
  set S : Set (Fin n) := {j | j ∉ I ∧ (g j).Nonempty} with hSdef
  have hset : {K : Set (EuclideanSpace ℝ (Fin d)) | ∃ j : Fin n, j ∉ I ∧ K = g j ∧ K.Nonempty}
      = g '' S := by
    ext K
    constructor
    · rintro ⟨j, hjI, rfl, hne⟩
      exact ⟨j, ⟨hjI, hne⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj.1, rfl, hj.2⟩
  rw [hset]
  have hinj : Set.InjOn g S := by
    intro j1 hj1 j2 hj2 heq
    by_contra hne
    have hKne : (g j1).Nonempty := hj1.2
    have hKface : IsFace a b (g j1) := ⟨hKne, insert j1 I, rfl⟩
    have hKmem : g j1 ∈ facetsOfFace a b Q := by
      rw [facetsOfFace_eq_faceOf_insert a b hS hB hQ I hI hd]
      exact ⟨j1, hj1.1, rfl, hKne⟩
    rw [facetsOfFace] at hKmem
    obtain ⟨_, _, hKdim⟩ := hKmem
    obtain ⟨JK, hKJK, hJKmem, hJKcard⟩ := face_eq_faceOf_tight_rows a b hS hB hKface
    have hJK1 : ∀ i ∈ insert j1 I, i ∈ JK := by
      intro i hi
      rw [hJKmem]
      intro z hz
      exact hz.2 i hi
    have hJK2 : ∀ i ∈ insert j2 I, i ∈ JK := by
      intro i hi
      rw [hJKmem]
      intro z hz
      have hz1 : z ∈ g j1 := hz
      rw [heq] at hz1
      have hz2 : z ∈ faceOf a b (insert j2 I) := hz1
      exact hz2.2 i hi
    have hunion : insert j1 I ∪ insert j2 I ⊆ JK := by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hJK1 x h
      · exact hJK2 x h
    have hnot : j1 ∉ insert j2 I := by
      simp [hne, hj1.1]
    have hsub2 : insert j1 (insert j2 I) ⊆ insert j1 I ∪ insert j2 I := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ hx
    have hcard2 : (insert j1 (insert j2 I)).card = I.card + 2 := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_insert_of_notMem hj2.1]
    have hQle : dim Q ≤ d := by
      have hle : Module.finrank ℝ (affineSpan ℝ Q).direction ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      simpa [dim] using hle
    have hJKc : JK.card = I.card + 1 := by
      rw [hJKcard, hc']
      omega
    have hcardle := Finset.card_le_card (Finset.Subset.trans hsub2 hunion)
    omega
  rw [hinj.encard_image]
  have hsub : S ⊆ ((Finset.univ.filter (fun j : Fin n => j ∉ I) : Finset (Fin n)) : Set (Fin n)) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj.1
  have hle := Set.encard_le_encard hsub
  have hcardf : (Finset.univ.filter (fun j : Fin n => j ∉ I)).card = n - I.card := by
    have hf : Finset.univ.filter (fun j : Fin n => j ∉ I) = Finset.univ \ I := by
      ext j
      simp
    rw [hf, Finset.card_sdiff]
    simp [Finset.card_univ]
  have henc : ((Finset.univ.filter (fun j : Fin n => j ∉ I) : Finset (Fin n)) : Set (Fin n)).encard
      = ((n - I.card : ℕ) : ℕ∞) := by
    rw [← hcardf, Set.encard_coe_eq_coe_finsetCard]
  exact hle.trans (le_of_eq henc)


end KleeWalkup67.FiveStep

open KleeWalkup67.FiveStep in
/-- **Facets of a face are cut out by single extra rows, and there are at most
`n - |I|` of them.** -/
theorem solution {d n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (hS : KleeWalkup67.FiveStep.IsSimple a b)
    (hB : Bornology.IsBounded (Hirsch.Hpoly a b))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : KleeWalkup67.FiveStep.IsFace a b Q)
    (I : Finset (Fin n))
    (hI : ∀ i, i ∈ I ↔ ∀ z ∈ Q, ⟪ a i, z⟫ = b i)
    (hd : 1 ≤ KleeWalkup67.FiveStep.dim Q) :
    KleeWalkup67.FiveStep.facetsOfFace a b Q =
        {K | ∃ j : Fin n, j ∉ I ∧ K = KleeWalkup67.FiveStep.faceOf a b (insert j I) ∧ K.Nonempty} ∧
      (KleeWalkup67.FiveStep.facetsOfFace a b Q).encard ≤ ((n - I.card : ℕ) : ℕ∞) :=
  ⟨KleeWalkup67.FiveStep.facetsOfFace_eq_faceOf_insert a b hS hB hQ I hI hd,
   KleeWalkup67.FiveStep.encard_facetsOfFace_le a b hS hB hQ I hI hd⟩
