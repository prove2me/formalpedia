-- Prove2me | solution 1 for MindUploadOpen.LocalMinor.convex_link_representation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:41.526081+00:00
-- url     : https://prove2.me/submissions/f432b3c0-8ff5-437a-b91f-7159772c1f7e

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion MindUploadOpen.LocalMinor

namespace P02H

lemma sd_comb_le {d : ℕ} {x x' y y' : Space d} {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : dist x x' ≤ r) (h2 : dist y y' ≤ r) :
    dist (a • x + b • y) (a • x' + b • y') ≤ r := by
  have hr : 0 ≤ r := dist_nonneg.trans h1
  rw [dist_pi_le_iff hr]
  intro i
  have e1 := (dist_pi_le_iff hr).1 h1 i
  have e2 := (dist_pi_le_iff hr).1 h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq] at e1 e2 ⊢
  rw [abs_le] at e1 e2 ⊢
  obtain ⟨e1a, e1b⟩ := e1
  obtain ⟨e2a, e2b⟩ := e2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left e1a ha, mul_le_mul_of_nonneg_left e2a hb]
  · nlinarith [mul_le_mul_of_nonneg_left e1b ha, mul_le_mul_of_nonneg_left e2b hb]

lemma sd_comb_lt {d : ℕ} {x x' y y' : Space d} {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h1 : dist x x' < r) (h2 : dist y y' < r) :
    dist (a • x + b • y) (a • x' + b • y') < r :=
  lt_of_le_of_lt (sd_comb_le ha hb hab (le_max_left _ _) (le_max_right _ _)) (max_lt h1 h2)

lemma sd_convex_closedBall {d : ℕ} (c : Space d) (r : ℝ) :
    Convex ℝ (Metric.closedBall c r) := by
  intro x hx y hy a b ha hb hab
  rw [Metric.mem_closedBall] at hx hy ⊢
  rw [← Convex.combo_self hab c]
  exact sd_comb_le ha hb hab hx hy

end P02H

lemma P02_region_iff {n d : ℕ} {U : Fin n → Set (Space d)} {C : Code n}
    (hU : codeOf U = C) (s t : Finset (Fin n)) :
    (∃ x, x ∈ (⋂ j ∈ s, U j) ∧ ∀ i ∈ t, x ∈ U i) ↔
      t ∪ s ∈ simplicialClosure C := by
  classical
  show _ ↔ ∃ c ∈ C, t ∪ s ⊆ c
  constructor
  · rintro ⟨x, hs, ht⟩
    rw [Set.mem_iInter₂] at hs
    refine ⟨Finset.univ.filter (fun i => x ∈ U i), ?_, ?_⟩
    · rw [← hU]
      exact ⟨x, fun i => by simp⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_union.1 hi with h | h
      exacts [ht i h, hs i h]
  · rintro ⟨c, hc, hsub⟩
    rw [← hU] at hc
    obtain ⟨x, hx⟩ := hc
    refine ⟨x, ?_, fun i hi => (hx i).2 (hsub (Finset.mem_union_left _ hi))⟩
    rw [Set.mem_iInter₂]
    exact fun i hi => (hx i).2 (hsub (Finset.mem_union_right _ hi))

lemma P02_extra {n d : ℕ} {U : Fin n → Set (Space d)} {C : Code n}
    (hU : codeOf U = C) {s : Finset (Fin n)} (hs : s ∉ C) (x : Space d)
    (hx : x ∈ (⋂ j ∈ s, U j)) : ∃ i, i ∉ s ∧ x ∈ U i := by
  classical
  rw [Set.mem_iInter₂] at hx
  by_contra h
  push_neg at h
  apply hs
  rw [← hU]
  exact ⟨x, fun i => ⟨fun hi => by by_contra hni; exact h i hni hi, fun hi => hx i hi⟩⟩

lemma P02_nerve {n d : ℕ} {U : Fin n → Set (Space d)} {C : Code n}
    (hU : codeOf U = C) {s : Finset (Fin n)} (hsK : s ∈ simplicialClosure C)
    (V : Fin n → Set (Space d)) (h1 : (⋃ i, V i).Nonempty)
    (h2 : ∀ t : Finset (Fin n), t.Nonempty →
      ((∃ x, ∀ i ∈ t, x ∈ V i) ↔
        (Disjoint t s ∧ ∃ x, x ∈ (⋂ j ∈ s, U j) ∧ ∀ i ∈ t, x ∈ U i))) :
    nerveOf V = faceLink (simplicialClosure C) s := by
  obtain ⟨c, hc, hsc⟩ := hsK
  ext t
  simp only [nerveOf, faceLink, Set.mem_setOf_eq]
  rcases t.eq_empty_or_nonempty with rfl | ht
  · rw [commonIntersection, if_pos rfl, convexHull_nonempty_iff]
    refine ⟨fun _ => ⟨⟨c, hc, Finset.empty_subset _⟩, Finset.disjoint_empty_left _, ?_⟩,
      fun _ => h1⟩
    rw [Finset.empty_union]
    exact ⟨c, hc, hsc⟩
  · rw [commonIntersection, if_neg ht.ne_empty]
    rw [show ({x | ∀ i ∈ t, x ∈ V i} : Set (Space d)).Nonempty ↔
      ∃ x, ∀ i ∈ t, x ∈ V i from Iff.rfl, h2 t ht, P02_region_iff hU]
    constructor
    · rintro ⟨hd, c', hc', hts⟩
      exact ⟨⟨c', hc', fun i hi => hts (Finset.mem_union_left _ hi)⟩, hd, c', hc', hts⟩
    · rintro ⟨_, hd, hts⟩
      exact ⟨hd, hts⟩

def P02T {d : ℕ} (K : Set (Space d)) (ε : ℝ) : Set (Space d) :=
  {x | ∃ y ∈ K, dist x y < ε}

lemma P02T_open {d : ℕ} (K : Set (Space d)) (ε : ℝ) : IsOpen (P02T K ε) := by
  have : P02T K ε = ⋃ y ∈ K, Metric.ball y ε := by
    ext x
    simp [P02T, Metric.mem_ball]
  rw [this]
  exact isOpen_biUnion fun y _ => Metric.isOpen_ball

lemma P02T_convex {d : ℕ} {K : Set (Space d)} (hK : Convex ℝ K) (ε : ℝ) :
    Convex ℝ (P02T K ε) := by
  intro x1 hx1 x2 hx2 a b ha hb hab
  obtain ⟨y1, hy1, h1⟩ := hx1
  obtain ⟨y2, hy2, h2⟩ := hx2
  exact ⟨a • y1 + b • y2, hK hy1 hy2 ha hb hab, P02H.sd_comb_lt ha hb hab h1 h2⟩

lemma P02T_self {d : ℕ} (K : Set (Space d)) {ε : ℝ} (hε : 0 < ε) : K ⊆ P02T K ε :=
  fun x hx => ⟨x, hx, by simpa using hε⟩

lemma P02T_iUnion {d n : ℕ} (K : Fin n → Set (Space d)) (ε : ℝ) :
    (⋃ i, P02T (K i) ε) = P02T (⋃ i, K i) ε := by
  ext x
  simp only [Set.mem_iUnion, P02T, Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, y, hy, h⟩
    exact ⟨y, ⟨i, hy⟩, h⟩
  · rintro ⟨y, ⟨i, hy⟩, h⟩
    exact ⟨i, y, hy, h⟩

lemma P02_thick {d : ℕ} {ι : Type*} (K : ι → Set (Space d))
    (t : Finset ι) (i0 : ι) (hi0 : i0 ∈ t) (hc : IsCompact (K i0))
    (hcl : ∀ i, IsClosed (K i)) (hemp : ∀ x, ¬ ∀ i ∈ t, x ∈ K i) :
    ∃ δ > 0, ∀ ε, ε ≤ δ → ∀ x, ¬ ∀ i ∈ t, x ∈ P02T (K i) ε := by
  classical
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hc
    (c := fun j => if j ∈ t then (K j)ᶜ else ∅)
    (fun j => by split_ifs; exacts [(hcl j).isOpen_compl, isOpen_empty])
    (by
      intro y _
      have := hemp y
      push_neg at this
      obtain ⟨j, hj, hyj⟩ := this
      exact Set.mem_iUnion.2 ⟨j, by simp [hj, hyj]⟩)
  refine ⟨δ / 2, by positivity, fun ε hεδ x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hx i0 hi0
  obtain ⟨j, hj⟩ := hleb y hy
  by_cases hjt : j ∈ t
  · simp only [hjt, if_true] at hj
    obtain ⟨z, hz, hxz⟩ := hx j hjt
    have : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball]
      have := dist_triangle z x y
      rw [dist_comm z x] at this
      linarith
    exact hj this hz
  · simp only [hjt, if_false] at hj
    exact hj (Metric.mem_ball_self hδ)

lemma P02_open {n d : ℕ} (C : Code n) (s : Finset (Fin n))
    (hsK : s ∈ simplicialClosure C) (hsC : s ∉ C) (h : OpenConvexIn n d C) :
    UnionRepresentable n d (faceLink (simplicialClosure C) s) := by
  classical
  obtain ⟨U, hUo, hU⟩ := h
  set R : Set (Space d) := ⋂ j ∈ s, U j with hR
  have hRo : IsOpen R := isOpen_biInter_finset (fun j _ => (hUo j).1)
  have hRc : Convex ℝ R := convex_iInter₂ fun j _ => (hUo j).2
  let V : Fin n → Set (Space d) := fun i => if i ∈ s then ∅ else R ∩ U i
  have hunion : (⋃ i, V i) = R := by
    ext x
    simp only [Set.mem_iUnion, V]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact hi.elim
      · exact hi.1
    · intro hx
      obtain ⟨i, his, hxi⟩ := P02_extra hU hsC x hx
      exact ⟨i, by rw [if_neg his]; exact ⟨hx, hxi⟩⟩
  refine ⟨V, fun i => ?_, by rw [hunion]; exact hRc, ?_⟩
  · simp only [V]
    split_ifs
    · exact ⟨isOpen_empty, convex_empty⟩
    · exact ⟨hRo.inter (hUo i).1, hRc.inter (hUo i).2⟩
  · refine P02_nerve hU hsK V ?_ ?_
    · rw [hunion]
      obtain ⟨x, hx, -⟩ := (P02_region_iff hU s ∅).2 (by simpa using hsK)
      exact ⟨x, hx⟩
    · intro t ht
      constructor
      · rintro ⟨x, hx⟩
        have hd : Disjoint t s := by
          rw [Finset.disjoint_left]
          intro i hit his
          have := hx i hit
          simp only [V, if_pos his] at this
          exact this
        refine ⟨hd, x, ?_, fun i hi => ?_⟩
        · obtain ⟨i0, hi0⟩ := ht
          have := hx i0 hi0
          simp only [V, if_neg (Finset.disjoint_left.1 hd hi0)] at this
          exact this.1
        · have := hx i hi
          simp only [V, if_neg (Finset.disjoint_left.1 hd hi)] at this
          exact this.2
      · rintro ⟨hd, x, hxR, hxt⟩
        refine ⟨x, fun i hi => ?_⟩
        simp only [V, if_neg (Finset.disjoint_left.1 hd hi)]
        exact ⟨hxR, hxt i hi⟩

lemma P02_closed {n d : ℕ} (C : Code n) (s : Finset (Fin n))
    (hsK : s ∈ simplicialClosure C) (hsC : s ∉ C) (h : ClosedConvexIn n d C) :
    UnionRepresentable n d (faceLink (simplicialClosure C) s) := by
  classical
  obtain ⟨U, hUc, hU⟩ := h
  set R : Set (Space d) := ⋂ j ∈ s, U j with hR
  have hRc : IsClosed R := isClosed_biInter (fun j _ => (hUc j).1)
  have hRv : Convex ℝ R := convex_iInter₂ fun j _ => (hUc j).2
  let p : Finset (Fin n) → Space d := fun t =>
    if h : ∃ x, x ∈ R ∧ ∀ i ∈ t, x ∈ U i then h.choose else 0
  have hp : ∀ t, (∃ x, x ∈ R ∧ ∀ i ∈ t, x ∈ U i) → p t ∈ R ∧ ∀ i ∈ t, p t ∈ U i := by
    intro t ht
    simp only [p, dif_pos ht]
    exact ht.choose_spec
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).1
    (Set.finite_range p).isBounded
  set B := Metric.closedBall (0 : Space d) r with hB
  have hpB : ∀ t, p t ∈ B := fun t => hr (Set.mem_range_self t)
  let K : Fin n → Set (Space d) := fun i => if i ∈ s then ∅ else R ∩ U i ∩ B
  have hKc : ∀ i, IsCompact (K i) := by
    intro i
    simp only [K]
    split_ifs
    · exact isCompact_empty
    · exact (isCompact_closedBall _ _).inter_left (hRc.inter (hUc i).1)
  have hKcl : ∀ i, IsClosed (K i) := fun i => (hKc i).isClosed
  have hKv : ∀ i, Convex ℝ (K i) := by
    intro i
    simp only [K]
    split_ifs
    · exact convex_empty
    · exact (hRv.inter (hUc i).2).inter (P02H.sd_convex_closedBall _ _)
  have hKiff : ∀ t : Finset (Fin n), t.Nonempty → ((∃ x, ∀ i ∈ t, x ∈ K i) ↔
      (Disjoint t s ∧ ∃ x, x ∈ R ∧ ∀ i ∈ t, x ∈ U i)) := by
    intro t ht
    constructor
    · rintro ⟨x, hx⟩
      have hd : Disjoint t s := by
        rw [Finset.disjoint_left]
        intro i hit his
        have := hx i hit
        simp only [K, if_pos his] at this
        exact this
      refine ⟨hd, x, ?_, fun i hi => ?_⟩
      · obtain ⟨i0, hi0⟩ := ht
        have := hx i0 hi0
        simp only [K, if_neg (Finset.disjoint_left.1 hd hi0)] at this
        exact this.1.1
      · have := hx i hi
        simp only [K, if_neg (Finset.disjoint_left.1 hd hi)] at this
        exact this.1.2
    · rintro ⟨hd, hex⟩
      obtain ⟨h1, h2⟩ := hp t hex
      refine ⟨p t, fun i hi => ?_⟩
      simp only [K, if_neg (Finset.disjoint_left.1 hd hi)]
      exact ⟨⟨h1, h2 i hi⟩, hpB t⟩
  have hev : ∀ t : Finset (Fin n), ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0),
      (∀ x, ¬ ∀ i ∈ t, x ∈ K i) → t.Nonempty →
        ∀ x, ¬ ∀ i ∈ t, x ∈ P02T (K i) ε := by
    intro t
    by_cases h : (∀ x, ¬ ∀ i ∈ t, x ∈ K i) ∧ t.Nonempty
    · obtain ⟨hemp, i0, hi0⟩ := h
      obtain ⟨δ, hδ, hδ'⟩ := P02_thick K t i0 hi0 (hKc i0) hKcl hemp
      filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
      exact fun _ _ => hδ' ε hε.2
    · exact Filter.Eventually.of_forall (fun ε h1 h2 => absurd ⟨h1, h2⟩ h)
  obtain ⟨ε, hεall, hεpos⟩ :=
    ((Filter.eventually_all.2 hev).and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  have hε : (0:ℝ) < ε := hεpos
  let V : Fin n → Set (Space d) := fun i => P02T (K i) ε
  have hKun : (⋃ i, K i) = R ∩ B := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      simp only [K] at hi
      split_ifs at hi
      · exact hi.elim
      · exact ⟨hi.1.1, hi.2⟩
    · rintro ⟨hxR, hxB⟩
      obtain ⟨i, his, hxi⟩ := P02_extra hU hsC x hxR
      exact ⟨i, by simp only [K, if_neg his]; exact ⟨⟨hxR, hxi⟩, hxB⟩⟩
  refine ⟨V, fun i => ⟨P02T_open _ _, P02T_convex (hKv i) _⟩, ?_, ?_⟩
  · show Convex ℝ (⋃ i, P02T (K i) ε)
    rw [P02T_iUnion, hKun]
    exact P02T_convex (hRv.inter (P02H.sd_convex_closedBall _ _)) _
  · refine P02_nerve hU hsK V ?_ ?_
    · obtain ⟨x, hx, -⟩ := (P02_region_iff hU s ∅).2 (by simpa using hsK)
      obtain ⟨hpR, -⟩ := hp ∅ ⟨x, hx, by simp⟩
      obtain ⟨i, his, hpi⟩ := P02_extra hU hsC _ hpR
      refine ⟨p ∅, Set.mem_iUnion.2 ⟨i, P02T_self _ hε ?_⟩⟩
      simp only [K, if_neg his]
      exact ⟨⟨hpR, hpi⟩, hpB ∅⟩
    · intro t ht
      rw [← hKiff t ht]
      constructor
      · rintro ⟨x, hx⟩
        by_contra hne
        push_neg at hne
        exact hεall t (fun y hy => by obtain ⟨i, hi, hyi⟩ := hne y; exact hyi (hy i hi)) ht x hx
      · rintro ⟨x, hx⟩
        exact ⟨x, fun i hi => P02T_self _ hε (hx i hi)⟩


theorem solution
    (n d : ℕ) (C : Code n) (hzero : ∅ ∈ C)
    (hconv : OpenConvexIn n d C ∨ ClosedConvexIn n d C) :
    ∀ s ∈ simplicialClosure C, s ∉ C →
      UnionRepresentable n d (faceLink (simplicialClosure C) s) := by
  intro s hs hsC
  rcases hconv with h | h
  · exact P02_open C s hs hsC h
  · exact P02_closed C s hs hsC h
