-- Prove2me | solution 1 for BorsukRetracts.isANR_union
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:33:31.328909+00:00
-- url     : https://prove2.me/submissions/d703e1b0-ba21-400e-88b5-71fee0a6f49d

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib

universe u v

open BorsukRetracts

theorem dug
    {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set X} (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (f : C(A, E)) :
    ∃ F : C(X, E), (∀ a : A, F a = f a) ∧
      Set.range F ⊆ convexHull ℝ (Set.range f) := by
  classical
  obtain ⟨hXm, hXt⟩ := hX
  letI : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  -- the open complement as a space
  let Ω : Set X := Aᶜ
  have hΩ : IsOpen Ω := hA_closed.isOpen_compl
  have hpos : ∀ x : Ω, 0 < Metric.infDist (x : X) A := fun x =>
    (hA_closed.notMem_iff_infDist_pos hA_ne).mp x.2
  -- radii and the cover
  let r : Ω → ℝ := fun x => Metric.infDist (x : X) A
  let U : Ω → Set Ω := fun i => {y | dist (y : X) (i : X) < r i / 4}
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    exact isOpen_lt ((continuous_subtype_val).dist continuous_const) continuous_const
  have hUc : (Set.univ : Set Ω) ⊆ ⋃ i, U i := by
    intro y _
    refine Set.mem_iUnion.2 ⟨y, ?_⟩
    show dist (y : X) (y : X) < r y / 4
    simp only [dist_self]
    have := hpos y
    positivity
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUc
  -- chosen points of A
  have hchoose : ∀ i : Ω, ∃ a ∈ A, dist (i : X) a < 2 * r i := by
    intro i
    have := hpos i
    exact (Metric.infDist_lt_iff hA_ne).1 (by simp only [r]; linarith)
  choose a ha hda using hchoose
  let F₀ : Ω → E := fun y => ∑ᶠ i, ρ i y • f ⟨a i, ha i⟩
  have hF₀c : Continuous F₀ := by
    exact ρ.continuous_finsum_smul (fun i x _ => continuousAt_const)
  -- key estimate
  have hkey : ∀ (i : Ω) (y : Ω), ρ i y ≠ 0 → ∀ b ∈ A, dist (a i) b ≤ 4 * dist (y : X) b := by
    intro i y h b hb
    have hy : dist (y : X) (i : X) < r i / 4 :=
      hρ i (subset_tsupport _ (Function.mem_support.2 h))
    have h1 : r i ≤ Metric.infDist (y : X) A + dist (i : X) (y : X) :=
      Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist (y : X) A ≤ dist (y : X) b := Metric.infDist_le_dist_of_mem hb
    have h3 := hda i
    have t1 := dist_triangle (a i) (i : X) b
    have t2 := dist_triangle (i : X) (y : X) b
    rw [dist_comm (a i) (i : X)] at t1
    have e := dist_comm (i : X) (y : X)
    linarith
  have hF₀hull : ∀ y : Ω, F₀ y ∈ convexHull ℝ (Set.range f) := by
    intro y
    exact ρ.finsum_smul_mem_convex (g := fun i _ => f ⟨a i, ha i⟩) (Set.mem_univ y)
      (fun i _ => subset_convexHull ℝ (Set.range f) (Set.mem_range_self _))
      (convex_convexHull ℝ _)
  let F : X → E := fun x => if h : x ∈ A then f ⟨x, h⟩ else F₀ ⟨x, h⟩
  have hFc : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ A
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hfδ⟩ := Metric.continuous_iff.1 f.continuous ⟨x, hx⟩ (ε / 2) (by linarith)
      refine ⟨δ / 4, by linarith, ?_⟩
      intro y hy
      have hFx : F x = f ⟨x, hx⟩ := by simp [F, hx]
      rw [hFx]
      by_cases hyA : y ∈ A
      · have hFy : F y = f ⟨y, hyA⟩ := by simp [F, hyA]
        rw [hFy]
        have : dist (⟨y, hyA⟩ : A) ⟨x, hx⟩ < δ := by
          rw [Subtype.dist_eq]; linarith
        linarith [hfδ _ this]
      · have hFy : F y = F₀ ⟨y, hyA⟩ := by simp [F, hyA]
        rw [hFy]
        have hmem : F₀ ⟨y, hyA⟩ ∈ Metric.closedBall (f ⟨x, hx⟩) (ε / 2) := by
          refine ρ.finsum_smul_mem_convex (g := fun i _ => f ⟨a i, ha i⟩) (Set.mem_univ _)
            ?_ (convex_closedBall _ _)
          intro i hi
          have h4 := hkey i ⟨y, hyA⟩ hi x hx
          have : dist (⟨a i, ha i⟩ : A) ⟨x, hx⟩ < δ := by
            rw [Subtype.dist_eq]; simp only at h4 ⊢; linarith
          exact Metric.mem_closedBall.2 (hfδ _ this).le
        have := Metric.mem_closedBall.1 hmem
        linarith
    · have hcont : ContinuousOn F Ω := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : Ω.domRestrict F = F₀ := by
          funext y
          show F y = F₀ y
          have hy : (y : X) ∉ A := y.2
          simp only [F, hy, dite_false]
        rw [this]
        exact hF₀c
      exact hcont.continuousAt (hΩ.mem_nhds hx)
  refine ⟨⟨F, hFc⟩, ?_, ?_⟩
  · intro b
    simp [F, b.2]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · simp only [ContinuousMap.coe_mk, F, hx, dite_true]
      exact subset_convexHull ℝ _ ⟨_, rfl⟩
    · simp only [ContinuousMap.coe_mk, F, hx, dite_false]
      exact hF₀hull _

theorem isAE_convex
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_ne : C.Nonempty) :
    IsAE ClassMetrizable.{u} C := by
  intro X _ hX A hA f
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · obtain ⟨c, hc⟩ := hC_ne
    refine ⟨ContinuousMap.const X ⟨c, hc⟩, ?_⟩
    intro a
    exact absurd a.2 (by simp [hAe])
  · let f' : C(A, E) := (ContinuousMap.mk Subtype.val continuous_subtype_val).comp f
    obtain ⟨F, hF, hFr⟩ := dug hX hA hAne f'
    have hsub : Set.range f' ⊆ C := by
      rintro _ ⟨a, rfl⟩
      exact (f a).2
    have hin : ∀ x, F x ∈ C := fun x =>
      (convexHull_min hsub hC_conv) (hFr ⟨x, rfl⟩)
    refine ⟨⟨fun x => ⟨F x, hin x⟩, F.continuous.subtype_mk _⟩, ?_⟩
    intro a
    apply Subtype.ext
    simp [hF a, f']

/-- The embedding `y ↦ d(y, ·) - d(y₀, ·)` into bounded continuous functions. -/
noncomputable def emb {Y : Type u} [MetricSpace Y] (y₀ y : Y) : BoundedContinuousFunction Y ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => dist y z - dist y₀ z)
    (by fun_prop) (dist y y₀) (fun z => by
      rw [Real.norm_eq_abs]; exact abs_dist_sub_le y y₀ z)

lemma emb_apply {Y : Type u} [MetricSpace Y] (y₀ y z : Y) :
    emb y₀ y z = dist y z - dist y₀ z := rfl

lemma emb_isometry {Y : Type u} [MetricSpace Y] (y₀ : Y) : Isometry (emb y₀) := by
  refine Isometry.of_dist_eq fun x y => le_antisymm ?_ ?_
  · refine (BoundedContinuousFunction.dist_le dist_nonneg).2 fun z => ?_
    rw [emb_apply, emb_apply, Real.dist_eq]
    have := abs_dist_sub_le x y z
    rwa [show dist x z - dist y₀ z - (dist y z - dist y₀ z) = dist x z - dist y z by ring]
  · have := BoundedContinuousFunction.dist_coe_le_dist (f := emb y₀ x) (g := emb y₀ y) y
    rw [emb_apply, emb_apply, Real.dist_eq] at this
    simp only [dist_self] at this
    have h2 := le_abs_self (dist x y - dist y₀ y - (0 - dist y₀ y))
    linarith

/-- A point of the convex hull is controlled by finitely many points of `Y`. -/
lemma hull_near {Y : Type u} [MetricSpace Y] (y₀ : Y) {c : BoundedContinuousFunction Y ℝ}
    (hc : c ∈ convexHull ℝ (Set.range (emb y₀))) :
    ∃ t : Finset Y, ∀ x : Y, ∃ y ∈ t, dist y x ≤ dist c (emb y₀ x) := by
  classical
  rw [mem_convexHull_iff_exists_fintype] at hc
  obtain ⟨ι, _, w, z, hw, hw1, hz, hcz⟩ := hc
  choose p hp using hz
  refine ⟨Finset.univ.image p, fun x => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ i, dist c (emb y₀ x) < dist (p i) x := fun i =>
    hcon _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have hval : c x - emb y₀ x x = ∑ i, w i * dist (p i) x := by
    have h1 : c x = ∑ i, w i * (dist (p i) x - dist y₀ x) := by
      rw [← hcz]
      simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
        BoundedContinuousFunction.coe_smul, smul_eq_mul, ← hp, emb_apply]
    rw [h1, emb_apply]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, dist_self]
    ring
  have hle : ∑ i, w i * dist (p i) x ≤ dist c (emb y₀ x) := by
    rw [← hval]
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist x
  have hge : dist c (emb y₀ x) < ∑ i, w i * dist (p i) x := by
    have h0 : dist c (emb y₀ x) = ∑ i, w i * dist c (emb y₀ x) := by
      rw [← Finset.sum_mul, hw1, one_mul]
    rw [h0]
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < w i := by
      by_contra h
      push_neg at h
      have : ∑ i, w i ≤ 0 := Finset.sum_nonpos h
      linarith
    exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hlt i).le (hw i))
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left (hlt i) hi⟩
  exact absurd hle (not_le.2 hge)

/-- Wojdysławski: `Y` is closed in the convex hull of its image. -/
lemma closure_inter_hull {Y : Type u} [MetricSpace Y] (y₀ : Y) {c : BoundedContinuousFunction Y ℝ}
    (hc : c ∈ convexHull ℝ (Set.range (emb y₀))) (hcl : c ∈ closure (Set.range (emb y₀))) :
    c ∈ Set.range (emb y₀) := by
  classical
  obtain ⟨t, ht⟩ := hull_near y₀ hc
  have hfin : IsClosed (emb y₀ '' (t : Set Y)) := (t.finite_toSet.image _).isClosed
  have : c ∈ closure (emb y₀ '' (t : Set Y)) := by
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hcl (ε / 2) (by linarith)
    obtain ⟨y, hy, hyx⟩ := ht x
    refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩
    have h1 := dist_triangle c (emb y₀ x) (emb y₀ y)
    rw [(emb_isometry y₀).dist_eq, dist_comm x y] at h1
    linarith
  rw [hfin.closure_eq] at this
  exact Set.image_subset_range _ _ this

/-- Every metrizable space embeds as a closed subset of a convex set in a normed space. -/
lemma exists_closed_embedding {Y : Type u} [TopologicalSpace Y] (hY : ClassMetrizable Y)
    (hne : Nonempty Y) :
    ∃ C : Set (BoundedContinuousFunction Y ℝ), Convex ℝ C ∧ C.Nonempty ∧
      ∃ e : Y → C, Topology.IsClosedEmbedding e := by
  obtain ⟨_, _⟩ := hY
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨y₀⟩ := hne
  have hin : ∀ y, emb y₀ y ∈ convexHull ℝ (Set.range (emb y₀)) := fun y =>
    subset_convexHull ℝ _ ⟨y, rfl⟩
  refine ⟨convexHull ℝ (Set.range (emb y₀)), convex_convexHull ℝ _, ⟨_, hin y₀⟩,
    fun y => ⟨emb y₀ y, hin y⟩, ?_⟩
  have hiso : Isometry (fun y => (⟨emb y₀ y, hin y⟩ : convexHull ℝ (Set.range (emb y₀)))) :=
    fun a b => emb_isometry y₀ a b
  refine ⟨hiso.isEmbedding, ?_⟩
  have : Set.range (fun y => (⟨emb y₀ y, hin y⟩ : convexHull ℝ (Set.range (emb y₀))))
      = Subtype.val ⁻¹' closure (Set.range (emb y₀)) := by
    ext c
    constructor
    · rintro ⟨y, rfl⟩
      exact subset_closure ⟨y, rfl⟩
    · intro h
      obtain ⟨y, hy⟩ := closure_inter_hull y₀ c.2 h
      exact ⟨y, Subtype.ext hy⟩
  rw [this]
  exact isClosed_closure.preimage continuous_subtype_val

lemma classMetrizable_of_metric (Z : Type u) [MetricSpace Z] : ClassMetrizable Z :=
  ⟨inferInstance, inferInstance⟩

/-- `ANR(𝔐) ⇒ ANE(𝔐)`. -/
theorem isANE_of_isANR' {Y : Type u} [TopologicalSpace Y] (hY : IsANR ClassMetrizable.{u} Y) :
    IsANE ClassMetrizable.{u} Y := by
  intro X _ hX A hA f
  rcases isEmpty_or_nonempty Y with hE | hne
  · have hAe : ∀ x, x ∉ A := fun x hx => hE.elim (f ⟨x, hx⟩)
    exact ⟨∅, isOpen_empty, fun x hx => (hAe x hx).elim,
      ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩, fun a => (hAe a a.2).elim⟩
  obtain ⟨C, hCc, hCn, e, he⟩ := exists_closed_embedding hY.1 hne
  obtain ⟨N, hN, hsub, r, hr⟩ := hY.2 C (classMetrizable_of_metric C) e he
  obtain ⟨G, hG⟩ := isAE_convex.{u} hCc hCn X hX A hA ((⟨e, he.continuous⟩ : C(Y, C)).comp f)
  let e' : Y ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  have hAU : A ⊆ G ⁻¹' N := by
    intro a ha
    have := hG ⟨a, ha⟩
    simp only at this
    show G a ∈ N
    rw [this]
    exact hsub ⟨_, rfl⟩
  refine ⟨G ⁻¹' N, hN.preimage G.continuous, hAU,
    ⟨fun x => e'.symm (r ⟨G x.1, x.2⟩), ?_⟩, ?_⟩
  · exact e'.symm.continuous.comp (r.continuous.comp
      ((G.continuous.comp continuous_subtype_val).subtype_mk _))
  · intro a
    have h1 : G a = e (f a) := hG a
    have h2 : r ⟨G a, hAU a.2⟩ = ⟨e (f a), ⟨_, rfl⟩⟩ := by
      have := hr ⟨e (f a), ⟨_, rfl⟩⟩
      rw [← this]
      congr 1
      exact Subtype.ext h1
    show e'.symm (r ⟨G a, hAU a.2⟩) = f a
    rw [h2]
    exact e'.symm_apply_apply (f a)

namespace UnionAux

/-- Continuity on `U` from continuity on the two pieces of a closed cover. -/
theorem contOn_cover {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {f : Z → Y}
    {U S T : Set Z} (hS : IsClosed S) (hT : IsClosed T) (hcov : U ⊆ S ∪ T)
    (h1 : ContinuousOn f (U ∩ S)) (h2 : ContinuousOn f (U ∩ T)) : ContinuousOn f U := by
  intro x hx
  have hU : U = (U ∩ S) ∪ (U ∩ T) := by
    ext z
    constructor
    · intro hz
      rcases hcov hz with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (h | h) <;> exact h.1
  rw [hU]
  apply ContinuousWithinAt.union
  · by_cases hxS : x ∈ S
    · exact h1 x ⟨hx, hxS⟩
    · apply continuousWithinAt_of_notMem_closure
      intro hc
      exact hxS ((closure_minimal Set.inter_subset_right hS) hc)
  · by_cases hxT : x ∈ T
    · exact h2 x ⟨hx, hxT⟩
    · apply continuousWithinAt_of_notMem_closure
      intro hc
      exact hxT ((closure_minimal Set.inter_subset_right hT) hc)

/-- Splitting a metrizable space along two closed sets. -/
theorem exists_split {Z : Type u} [TopologicalSpace Z] (hZ : ClassMetrizable Z)
    {A₁ A₂ : Set Z} (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) :
    ∃ Z₁ Z₂ : Set Z, IsClosed Z₁ ∧ IsClosed Z₂ ∧ Z₁ ∪ Z₂ = Set.univ ∧
      A₁ ⊆ Z₁ ∧ A₂ ⊆ Z₂ ∧ A₂ ∩ Z₁ ⊆ A₁ ∧ A₁ ∩ Z₂ ⊆ A₂ := by
  obtain ⟨hZm, hZt⟩ := hZ
  letI : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  rcases A₁.eq_empty_or_nonempty with he1 | hn1
  · refine ⟨∅, Set.univ, isClosed_empty, isClosed_univ, by simp, by simp [he1],
      Set.subset_univ _, by simp, by simp [he1]⟩
  rcases A₂.eq_empty_or_nonempty with he2 | hn2
  · refine ⟨Set.univ, ∅, isClosed_univ, isClosed_empty, by simp, Set.subset_univ _,
      by simp [he2], by simp [he2], by simp⟩
  refine ⟨{z | Metric.infDist z A₁ ≤ Metric.infDist z A₂},
    {z | Metric.infDist z A₂ ≤ Metric.infDist z A₁},
    isClosed_le (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _),
    isClosed_le (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _), ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact le_total _ _
  · intro z hz
    show Metric.infDist z A₁ ≤ Metric.infDist z A₂
    rw [Metric.infDist_zero_of_mem hz]; exact Metric.infDist_nonneg
  · intro z hz
    show Metric.infDist z A₂ ≤ Metric.infDist z A₁
    rw [Metric.infDist_zero_of_mem hz]; exact Metric.infDist_nonneg
  · rintro z ⟨hz2, hz1⟩
    have hz1' : Metric.infDist z A₁ ≤ Metric.infDist z A₂ := hz1
    rw [Metric.infDist_zero_of_mem hz2] at hz1'
    have h0 : Metric.infDist z A₁ = 0 := le_antisymm hz1' Metric.infDist_nonneg
    rw [← h₁.closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hn1).mpr h0
  · rintro z ⟨hz1, hz2⟩
    have hz2' : Metric.infDist z A₂ ≤ Metric.infDist z A₁ := hz2
    rw [Metric.infDist_zero_of_mem hz1] at hz2'
    have h0 : Metric.infDist z A₂ = 0 := le_antisymm hz2' Metric.infDist_nonneg
    rw [← h₂.closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hn2).mpr h0

/-- Relative ANE extension inside a closed subset `S`. -/
theorem rel_ext {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {Y : Set X}
    (hY : IsANE ClassMetrizable.{u} Y) (hZ : ClassMetrizable Z) {S B : Set Z}
    (hS : IsClosed S) (hB : IsClosed B) (hBS : B ⊆ S) (φ : Z → X)
    (hφ : ContinuousOn φ B) (hmap : Set.MapsTo φ B Y) :
    ∃ O : Set Z, IsOpen O ∧ B ⊆ O ∧ ∃ ψ : Z → X, ContinuousOn ψ (O ∩ S) ∧
      Set.MapsTo ψ (O ∩ S) Y ∧ Set.EqOn ψ φ B := by
  classical
  obtain ⟨hZm, hZt⟩ := hZ
  have hSm : ClassMetrizable S := ⟨inferInstance, inferInstance⟩
  let B' : Set S := Subtype.val ⁻¹' B
  have hB' : IsClosed B' := hB.preimage continuous_subtype_val
  let f' : C(B', Y) := ⟨fun b => ⟨φ b.1.1, hmap b.2⟩, by
    apply Continuous.subtype_mk
    have hc := continuousOn_iff_continuous_domRestrict.mp hφ
    have : (fun b : B' => φ b.1.1) = B.domRestrict φ ∘ (fun b : B' => (⟨b.1.1, b.2⟩ : B)) := rfl
    rw [this]
    exact hc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  obtain ⟨U', hU'o, hBU', F', hF'⟩ := hY S hSm B' hB' f'
  obtain ⟨O, hO, hOU'⟩ := isOpen_induced_iff.mp hU'o
  have hmemU' : ∀ z (h : z ∈ O ∩ S), (⟨z, h.2⟩ : S) ∈ U' := by
    intro z h
    rw [← hOU']; exact h.1
  let ψ : Z → X := fun z => if h : z ∈ O ∩ S then (F' ⟨⟨z, h.2⟩, hmemU' z h⟩ : X) else φ z
  have hψeq : ∀ z (h : z ∈ O ∩ S), ψ z = (F' ⟨⟨z, h.2⟩, hmemU' z h⟩ : X) := by
    intro z h; simp only [ψ, dif_pos h]
  have hBO : B ⊆ O := by
    intro z hz
    have : (⟨z, hBS hz⟩ : S) ∈ U' := hBU' (show (⟨z, hBS hz⟩ : S) ∈ B' from hz)
    rw [← hOU'] at this
    exact this
  refine ⟨O, hO, hBO, ψ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (O ∩ S).domRestrict ψ =
        (fun w : U' => (F' w : X)) ∘ (fun z : ↥(O ∩ S) => (⟨⟨z.1, z.2.2⟩, hmemU' z.1 z.2⟩ : U')) := by
      funext z
      exact hψeq z.1 z.2
    rw [this]
    exact (continuous_subtype_val.comp F'.continuous).comp
      (((continuous_subtype_val).subtype_mk _).subtype_mk _)
  · intro z hz
    rw [hψeq z hz]
    exact (F' _).2
  · intro z hz
    have h : z ∈ O ∩ S := ⟨hBO hz, hBS hz⟩
    rw [hψeq z h]
    have := hF' ⟨⟨z, hBS hz⟩, hz⟩
    simp only at this
    rw [this]
    rfl

theorem isANE_union {X : Type u} [TopologicalSpace X]
    {X₁ X₂ : Set X} (h₁_closed : IsClosed X₁) (h₂_closed : IsClosed X₂)
    (h_union : X₁ ∪ X₂ = Set.univ)
    (h₁ : IsANE ClassMetrizable.{u} X₁)
    (h₂ : IsANE ClassMetrizable.{u} X₂)
    (h₁₂ : IsANE ClassMetrizable.{u} (X₁ ∩ X₂ : Set X)) :
    IsANE ClassMetrizable.{u} X := by
  intro Z _ hZ A hA f
  rcases A.eq_empty_or_nonempty with hAe | ⟨a₀, ha₀⟩
  · subst hAe
    exact ⟨∅, isOpen_empty, fun x hx => hx.elim,
      ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩, fun a => a.2.elim⟩
  classical
  let x₀ : X := f ⟨a₀, ha₀⟩
  let φ : Z → X := fun z => if h : z ∈ A then f ⟨z, h⟩ else x₀
  have hφ : ContinuousOn φ A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict φ = f := by
      funext z
      simp [φ, Set.domRestrict, z.2]
    rw [this]; exact f.continuous
  have hφA : ∀ (z : Z) (h : z ∈ A), φ z = f ⟨z, h⟩ := fun z h => by simp [φ, h]
  -- main construction
  suffices H : ∃ U : Set Z, IsOpen U ∧ A ⊆ U ∧ ∃ ψ : Z → X, ContinuousOn ψ U ∧ Set.EqOn ψ φ A by
    obtain ⟨U, hUo, hAU, ψ, hψc, hψe⟩ := H
    refine ⟨U, hUo, hAU, ⟨U.domRestrict ψ, continuousOn_iff_continuous_domRestrict.mp hψc⟩, ?_⟩
    intro a
    show ψ a = f a
    rw [hψe a.2, hφA a.1 a.2]
  obtain ⟨hZm, hZt⟩ := hZ
  letI : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
  let A₁ : Set Z := A ∩ φ ⁻¹' X₁
  let A₂ : Set Z := A ∩ φ ⁻¹' X₂
  have hA₁ : IsClosed A₁ := hφ.preimage_isClosed_of_isClosed hA h₁_closed
  have hA₂ : IsClosed A₂ := hφ.preimage_isClosed_of_isClosed hA h₂_closed
  have hAcov : ∀ z ∈ A, z ∈ A₁ ∨ z ∈ A₂ := by
    intro z hz
    have : φ z ∈ X₁ ∪ X₂ := by rw [h_union]; trivial
    rcases this with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hZcov, hA₁Z, hA₂Z, h21, h12⟩ :=
    exists_split ⟨hZm, hZt⟩ hA₁ hA₂
  have hAZ₁ : ∀ z ∈ A, z ∈ Z₁ → z ∈ A₁ := by
    intro z hz hz1
    rcases hAcov z hz with h | h
    · exact h
    · exact h21 ⟨h, hz1⟩
  have hAZ₂ : ∀ z ∈ A, z ∈ Z₂ → z ∈ A₂ := by
    intro z hz hz2
    rcases hAcov z hz with h | h
    · exact h12 ⟨h, hz2⟩
    · exact h
  let Z₀ : Set Z := Z₁ ∩ Z₂
  let A₀ : Set Z := A₁ ∩ A₂
  have hZ₀ : IsClosed Z₀ := hZ₁.inter hZ₂
  have hA₀ : IsClosed A₀ := hA₁.inter hA₂
  have hA₀Z₀ : A₀ ⊆ Z₀ := fun z hz => ⟨hA₁Z hz.1, hA₂Z hz.2⟩
  have hA₀A : A₀ ⊆ A := fun z hz => hz.1.1
  obtain ⟨O₀, hO₀, hA₀O₀, ψ₀, hψ₀c, hψ₀m, hψ₀e⟩ :=
    rel_ext h₁₂ ⟨hZm, hZt⟩ hZ₀ hA₀ hA₀Z₀ φ (hφ.mono hA₀A) (fun z hz => ⟨hz.1.2, hz.2.2⟩)
  obtain ⟨P, hPo, hA₀P, hPcl⟩ := normal_exists_closure_subset hA₀ (hO₀.union hZ₀.isOpen_compl)
    (fun z hz => Or.inl (hA₀O₀ hz))
  let C₀ : Set Z := closure P ∩ Z₀
  have hC₀ : IsClosed C₀ := isClosed_closure.inter hZ₀
  have hC₀O : C₀ ⊆ O₀ ∩ Z₀ := by
    intro z hz
    rcases hPcl hz.1 with h | h
    · exact ⟨h, hz.2⟩
    · exact (h hz.2).elim
  let φ' : Z → X := fun z => if z ∈ A then φ z else ψ₀ z
  have hφ'C : Set.EqOn φ' ψ₀ C₀ := by
    intro z hz
    by_cases h : z ∈ A
    · simp only [φ', h, if_true]
      exact (hψ₀e ⟨hAZ₁ z h hz.2.1, hAZ₂ z h hz.2.2⟩).symm
    · simp only [φ', h, if_false]
  have hφ'A : Set.EqOn φ' φ A := by
    intro z hz
    simp only [φ', hz, if_true]
  have hφ'cC : ContinuousOn φ' C₀ := ((hψ₀c.mono hC₀O).congr hφ'C)
  -- extension over Z₁
  let B₁ : Set Z := A₁ ∪ C₀
  let B₂ : Set Z := A₂ ∪ C₀
  have hB₁ : IsClosed B₁ := hA₁.union hC₀
  have hB₂ : IsClosed B₂ := hA₂.union hC₀
  have hB₁Z : B₁ ⊆ Z₁ := by
    rintro z (h | h)
    · exact hA₁Z h
    · exact h.2.1
  have hB₂Z : B₂ ⊆ Z₂ := by
    rintro z (h | h)
    · exact hA₂Z h
    · exact h.2.2
  have hφ'c₁ : ContinuousOn φ' B₁ :=
    ContinuousOn.union_of_isClosed ((hφ.mono fun z hz => hz.1).congr
      (fun z hz => hφ'A hz.1)) hφ'cC hA₁ hC₀
  have hφ'c₂ : ContinuousOn φ' B₂ :=
    ContinuousOn.union_of_isClosed ((hφ.mono fun z hz => hz.1).congr
      (fun z hz => hφ'A hz.1)) hφ'cC hA₂ hC₀
  have hφ'm₁ : Set.MapsTo φ' B₁ X₁ := by
    rintro z (h | h)
    · rw [hφ'A h.1]; exact h.2
    · rw [hφ'C h]; exact (hψ₀m (hC₀O h)).1
  have hφ'm₂ : Set.MapsTo φ' B₂ X₂ := by
    rintro z (h | h)
    · rw [hφ'A h.1]; exact h.2
    · rw [hφ'C h]; exact (hψ₀m (hC₀O h)).2
  obtain ⟨O₁, hO₁, hB₁O₁, ψ₁, hψ₁c, -, hψ₁e⟩ :=
    rel_ext h₁ ⟨hZm, hZt⟩ hZ₁ hB₁ hB₁Z φ' hφ'c₁ hφ'm₁
  obtain ⟨O₂, hO₂, hB₂O₂, ψ₂, hψ₂c, -, hψ₂e⟩ :=
    rel_ext h₂ ⟨hZm, hZt⟩ hZ₂ hB₂ hB₂Z φ' hφ'c₂ hφ'm₂
  let U : Set Z := (O₁ ∪ Z₁ᶜ) ∩ (O₂ ∪ Z₂ᶜ) ∩ (P ∪ Z₀ᶜ)
  have hU : IsOpen U :=
    ((hO₁.union hZ₁.isOpen_compl).inter (hO₂.union hZ₂.isOpen_compl)).inter
      (hPo.union hZ₀.isOpen_compl)
  have hAU : A ⊆ U := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : z ∈ Z₁
      · exact Or.inl (hB₁O₁ (Or.inl (hAZ₁ z hz h)))
      · exact Or.inr h
    · by_cases h : z ∈ Z₂
      · exact Or.inl (hB₂O₂ (Or.inl (hAZ₂ z hz h)))
      · exact Or.inr h
    · by_cases h : z ∈ Z₀
      · exact Or.inl (hA₀P ⟨hAZ₁ z hz h.1, hAZ₂ z hz h.2⟩)
      · exact Or.inr h
  let ψ : Z → X := fun z => if z ∈ Z₁ then ψ₁ z else ψ₂ z
  have hUZ₁ : U ∩ Z₁ ⊆ O₁ ∩ Z₁ := by
    intro z hz
    rcases hz.1.1.1 with h | h
    · exact ⟨h, hz.2⟩
    · exact (h hz.2).elim
  have hUZ₂ : U ∩ Z₂ ⊆ O₂ ∩ Z₂ := by
    intro z hz
    rcases hz.1.1.2 with h | h
    · exact ⟨h, hz.2⟩
    · exact (h hz.2).elim
  have hUZ₀ : U ∩ Z₀ ⊆ C₀ := by
    intro z hz
    rcases hz.1.2 with h | h
    · exact ⟨subset_closure h, hz.2⟩
    · exact (h hz.2).elim
  have hψ₁ : Set.EqOn ψ ψ₁ (U ∩ Z₁) := by
    intro z hz
    simp only [ψ, hz.2, if_true]
  have hψ₂ : Set.EqOn ψ ψ₂ (U ∩ Z₂) := by
    intro z hz
    by_cases h : z ∈ Z₁
    · simp only [ψ, h, if_true]
      have hC : z ∈ C₀ := hUZ₀ ⟨hz.1, h, hz.2⟩
      rw [hψ₁e (Or.inr hC), hψ₂e (Or.inr hC)]
    · simp only [ψ, h, if_false]
  refine ⟨U, hU, hAU, ψ, ?_, ?_⟩
  · refine contOn_cover hZ₁ hZ₂ (fun z _ => by rw [hZcov]; trivial) ?_ ?_
    · exact (hψ₁c.mono hUZ₁).congr hψ₁
    · exact (hψ₂c.mono hUZ₂).congr hψ₂
  · intro z hz
    by_cases h : z ∈ Z₁
    · rw [hψ₁ ⟨hAU hz, h⟩, hψ₁e (Or.inl (hAZ₁ z hz h)), hφ'A hz]
    · have h2 : z ∈ Z₂ := by
        have : z ∈ Z₁ ∪ Z₂ := by rw [hZcov]; trivial
        exact this.resolve_left h
      rw [hψ₂ ⟨hAU hz, h2⟩, hψ₂e (Or.inl (hAZ₂ z hz h2)), hφ'A hz]

end UnionAux

theorem solution {X : Type u} [TopologicalSpace X] (hX : ClassMetrizable X)
    {X₁ X₂ : Set X} (h₁_closed : IsClosed X₁) (h₂_closed : IsClosed X₂)
    (h_union : X₁ ∪ X₂ = Set.univ)
    (h₁ : IsANR ClassMetrizable.{u} X₁)
    (h₂ : IsANR ClassMetrizable.{u} X₂)
    (h₁₂ : IsANR ClassMetrizable.{u} (X₁ ∩ X₂ : Set X)) :
    IsANR ClassMetrizable.{u} X := by
  have hY : IsANE ClassMetrizable.{u} X :=
    UnionAux.isANE_union h₁_closed h₂_closed h_union (isANE_of_isANR' h₁) (isANE_of_isANR' h₂)
      (isANE_of_isANR' h₁₂)
  refine ⟨hX, ?_⟩
  intro W _ hW e he
  let e' : X ≃ₜ Set.range e := he.isEmbedding.toHomeomorph
  obtain ⟨U, hUopen, hU, F, hF⟩ :=
    hY W hW (Set.range e) he.isClosed_range ⟨e'.symm, e'.symm.continuous⟩
  refine ⟨U, hUopen, hU, (⟨e', e'.continuous⟩ : C(X, Set.range e)).comp F, ?_⟩
  intro a
  change e' (F ⟨a.1, hU a.2⟩) = a
  rw [hF]
  exact e'.apply_symm_apply a
