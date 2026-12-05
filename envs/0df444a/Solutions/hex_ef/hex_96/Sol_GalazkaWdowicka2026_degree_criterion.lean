-- Prove2me | solution 1 for GalazkaWdowicka2026.degree_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T02:01:31.392539+00:00
-- url     : https://prove2.me/submissions/1bed8657-99ec-4c7c-a28d-8bd83163e079

import Definitions.hex_56.hex_17.Def_GalazkaWdowicka2026_Defs

set_option linter.unusedSectionVars false

namespace GalazkaWdowicka2026.Lib

open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  (r : V → ℕ)

@[simp] lemma adj_base_mid (v : V) (p : Σ v, Fin (r v)) :
    (corona H r).Adj (Sum.inl v) (Sum.inr (Sum.inl p)) ↔ p.1 = v := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma adj_mid_base (v : V) (p : Σ v, Fin (r v)) :
    (corona H r).Adj (Sum.inr (Sum.inl p)) (Sum.inl v) ↔ p.1 = v := by
  rw [SimpleGraph.adj_comm]; exact adj_base_mid H r v p

@[simp] lemma adj_mid_leaf (p q : Σ v, Fin (r v)) :
    (corona H r).Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr (Sum.inl q))) ↔ p = q := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma adj_leaf_mid (p q : Σ v, Fin (r v)) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl q))) (Sum.inr (Sum.inl p)) ↔ p = q := by
  rw [SimpleGraph.adj_comm]; exact adj_mid_leaf H r p q

@[simp] lemma adj_base_sub (v : V) (e : H.edgeSet) :
    (corona H r).Adj (Sum.inl v) (Sum.inr (Sum.inr (Sum.inr e))) ↔ v ∈ (e : Sym2 V) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma adj_sub_base (v : V) (e : H.edgeSet) :
    (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) (Sum.inl v) ↔ v ∈ (e : Sym2 V) := by
  rw [SimpleGraph.adj_comm]; exact adj_base_sub H r v e

@[simp] lemma not_adj_base_base (v w : V) : ¬ (corona H r).Adj (Sum.inl v) (Sum.inl w) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_base_leaf (v : V) (p : Σ v, Fin (r v)) :
    ¬ (corona H r).Adj (Sum.inl v) (Sum.inr (Sum.inr (Sum.inl p))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_leaf_base (v : V) (p : Σ v, Fin (r v)) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inl v) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_mid_mid (p q : Σ v, Fin (r v)) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_leaf_leaf (p q : Σ v, Fin (r v)) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inl q))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_mid_sub (p : Σ v, Fin (r v)) (e : H.edgeSet) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr (Sum.inr e))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_sub_mid (p : Σ v, Fin (r v)) (e : H.edgeSet) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) (Sum.inr (Sum.inl p)) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_leaf_sub (p : Σ v, Fin (r v)) (e : H.edgeSet) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inl p))) (Sum.inr (Sum.inr (Sum.inr e))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_sub_leaf (p : Σ v, Fin (r v)) (e : H.edgeSet) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) (Sum.inr (Sum.inr (Sum.inl p))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

@[simp] lemma not_adj_sub_sub (e f : H.edgeSet) :
    ¬ (corona H r).Adj (Sum.inr (Sum.inr (Sum.inr e))) (Sum.inr (Sum.inr (Sum.inr f))) := by
  simp [corona, SimpleGraph.fromRel_adj, crel]

variable {H r}

@[simp] lemma mem_Phi_base (X : Finset V) (v : V) : (Sum.inl v : CV H r) ∈ Phi H r X ↔ v ∈ X := by
  simp [Phi]

@[simp] lemma mem_Phi_mid (X : Finset V) (p : Σ v, Fin (r v)) :
    (Sum.inr (Sum.inl p) : CV H r) ∈ Phi H r X := by
  simp [Phi]

@[simp] lemma mem_Phi_leaf (X : Finset V) (p : Σ v, Fin (r v)) :
    (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∈ Phi H r X ↔ p.1 ∈ X := by
  simp [Phi]

@[simp] lemma mem_Phi_sub (X : Finset V) (e : H.edgeSet) :
    (Sum.inr (Sum.inr (Sum.inr e)) : CV H r) ∈ Phi H r X ↔ ∀ v ∈ (e : Sym2 V), v ∉ X := by
  simp [Phi, uncovered]

lemma card_Phi (X : Finset V) : (Phi H r X).card = R r + fcost H r X := by
  have h1 : ((uncovered H X).subtype (· ∈ H.edgeSet)).card = (uncovered H X).card := by
    rw [card_subtype, filter_true_of_mem]
    intro e he; simp [uncovered] at he; exact he.1
  simp only [Phi, card_disjSum, card_sigma, card_univ, Fintype.card_fin, h1, fcost, fcostB, R,
    Fintype.card_sigma, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  ring

end
end GalazkaWdowicka2026.Lib

namespace GalazkaWdowicka2026.Lib

open Finset

section
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

/-- A certified dominating set contains every arm middle. -/
lemma mid_mem_of_cert {D : Finset (CV H r)} (hD : IsCertDom (corona H r) D)
    (p : Σ v, Fin (r v)) : (Sum.inr (Sum.inl p) : CV H r) ∈ D := by
  by_contra hm
  have hl : (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∈ D := by
    by_contra hl
    obtain ⟨y, hy, hadj⟩ := hD.1 _ hl
    rcases y with v | q | q | e <;> simp at hadj
    subst hadj; exact hm hy
  apply hD.2 _ hl
  rw [Finset.card_eq_one]
  refine ⟨Sum.inr (Sum.inl p), ?_⟩
  ext y
  rcases y with v | q | q | e <;> simp [eq_comm]
  rintro rfl; exact hm

/-- At a middle vertex in a certified set, the base vertex and the leaf have the same status. -/
lemma leaf_mem_iff_of_cert {D : Finset (CV H r)} (hD : IsCertDom (corona H r) D)
    (p : Σ v, Fin (r v)) :
    (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∈ D ↔ (Sum.inl p.1 : CV H r) ∈ D := by
  have hm := mid_mem_of_cert hD p
  have h := hD.2 _ hm
  by_contra hne
  apply h
  rw [Finset.card_eq_one]
  by_cases hb : (Sum.inl p.1 : CV H r) ∈ D
  · have hl : (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∉ D := fun hl => hne ⟨fun _ => hb, fun _ => hl⟩
    refine ⟨Sum.inr (Sum.inr (Sum.inl p)), ?_⟩
    ext y
    rcases y with v | q | q | e <;> simp
    · rintro rfl; exact hb
    · constructor
      · rintro ⟨rfl, -⟩; rfl
      · rintro rfl; exact ⟨rfl, hl⟩
  · have hl : (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∈ D := by
      by_contra hl; exact hne ⟨fun h => absurd h hl, fun h => absurd h hb⟩
    refine ⟨Sum.inl p.1, ?_⟩
    ext y
    rcases y with v | q | q | e <;> simp
    · constructor
      · rintro ⟨h1, -⟩; exact h1.symm
      · rintro rfl; exact ⟨rfl, hb⟩
    · rintro rfl; exact hl

/-- `Φ(D ∩ V) ⊆ D` for every certified dominating set `D`. -/
lemma Phi_subset_of_cert {D : Finset (CV H r)} (hD : IsCertDom (corona H r) D) (X : Finset V)
    (hX : ∀ v, v ∈ X ↔ (Sum.inl v : CV H r) ∈ D) : Phi H r X ⊆ D := by
  intro x hx
  rcases x with v | p | p | e
  · exact (hX v).1 ((mem_Phi_base X v).1 hx)
  · exact mid_mem_of_cert hD p
  · exact (leaf_mem_iff_of_cert hD p).2 ((hX _).1 ((mem_Phi_leaf X p).1 hx))
  · rw [mem_Phi_sub] at hx
    by_contra hn
    obtain ⟨y, hy, hadj⟩ := hD.1 _ hn
    rcases y with v | q | q | f <;> simp at hadj
    exact hx v hadj ((hX v).2 hy)

theorem lower_bound' (D : Finset (CV H r)) (hD : IsCertDom (corona H r) D) (X : Finset V)
    (hX : ∀ v, v ∈ X ↔ (Sum.inl v : CV H r) ∈ D) : R r + fcost H r X ≤ D.card := by
  rw [← card_Phi]; exact card_le_card (Phi_subset_of_cert hD X hX)

end

section Upper
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

/-- Edges at `v` whose other end is outside `X`. -/
def outEdges (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V) (v : V) : Finset (Sym2 V) :=
  H.edgeFinset.filter (fun e => v ∈ e ∧ ∀ w ∈ e, w ≠ v → w ∉ X)

lemma uncovered_erase (X : Finset V) (v : V) (hv : v ∈ X) :
    uncovered H (X.erase v) = uncovered H X ∪ outEdges H X v ∧
    Disjoint (uncovered H X) (outEdges H X v) := by
  constructor
  · ext e
    simp only [uncovered, outEdges, mem_union, mem_filter, mem_erase]
    constructor
    · rintro ⟨he, h⟩
      by_cases hve : v ∈ e
      · exact Or.inr ⟨he, hve, fun w hw hwv => fun hwX => h w hw ⟨hwv, hwX⟩⟩
      · exact Or.inl ⟨he, fun w hw hwX => h w hw ⟨fun h' => hve (h' ▸ hw), hwX⟩⟩
    · rintro (⟨he, h⟩ | ⟨he, hve, h⟩)
      · exact ⟨he, fun w hw ⟨_, hwX⟩ => h w hw hwX⟩
      · exact ⟨he, fun w hw ⟨hwv, hwX⟩ => h w hw hwv hwX⟩
  · rw [disjoint_left]
    intro e h1 h2
    simp only [uncovered, outEdges, mem_filter] at h1 h2
    exact h1.2 v h2.2.1 hv

lemma fcost_erase (X : Finset V) (v : V) (hv : v ∈ X) :
    fcost H r (X.erase v) + (r v + 1) = fcost H r X + (outEdges H X v).card := by
  obtain ⟨h1, h2⟩ := uncovered_erase (H := H) X v hv
  simp only [fcost, fcostB, h1, card_union_of_disjoint h2]
  rw [← sum_erase_add X _ hv]
  ring

lemma outEdges_card_ge_of_min {X : Finset V} (hX : IsFMin H r X) {v : V} (hv : v ∈ X) :
    r v + 1 ≤ (outEdges H X v).card := by
  have := fcost_erase (H := H) (r := r) X v hv
  have := hX (X.erase v)
  omega

section Count
variable {W : Type*} [Fintype W]

open Classical in
lemma outCount_ne_one_of_none (G : SimpleGraph W) (D : Finset W) (x : W)
    (h : ∀ y, G.Adj x y → y ∈ D) : (univ.filter (fun y => G.Adj x y ∧ y ∉ D)).card ≠ 1 := by
  intro h1
  obtain ⟨a, ha⟩ := card_eq_one.1 h1
  have : a ∈ univ.filter (fun y => G.Adj x y ∧ y ∉ D) := ha ▸ mem_singleton_self a
  rw [mem_filter] at this
  exact this.2.2 (h a this.2.1)

open Classical in
lemma outCount_ne_one_of_two (G : SimpleGraph W) (D : Finset W) (x a b : W)
    (ha : G.Adj x a ∧ a ∉ D) (hb : G.Adj x b ∧ b ∉ D) (hab : a ≠ b) :
    (univ.filter (fun y => G.Adj x y ∧ y ∉ D)).card ≠ 1 := by
  intro h1
  obtain ⟨c, hc⟩ := card_eq_one.1 h1
  have ma : a ∈ univ.filter (fun y => G.Adj x y ∧ y ∉ D) := by simp [ha]
  have mb : b ∈ univ.filter (fun y => G.Adj x y ∧ y ∉ D) := by simp [hb]
  rw [hc, mem_singleton] at ma mb
  exact hab (ma.trans mb.symm)

end Count

/-- A minimiser of `f_b` gives a certified dominating set `Φ(X)`. -/
lemma Phi_cert_of_min (hr : ∀ v, 1 ≤ r v) {X : Finset V} (hX : IsFMin H r X) :
    IsCertDom (corona H r) (Phi H r X) := by
  constructor
  · intro x hx
    rcases x with v | p | p | e
    · exact ⟨Sum.inr (Sum.inl ⟨v, ⟨0, hr v⟩⟩), by simp, by simp⟩
    · simp at hx
    · exact ⟨Sum.inr (Sum.inl p), by simp, by simp⟩
    · rw [mem_Phi_sub] at hx
      push Not at hx
      obtain ⟨v, hve, hvX⟩ := hx
      exact ⟨Sum.inl v, by simpa using hvX, by simpa using hve⟩
  · intro x hx
    rcases x with v | p | p | e
    · rw [mem_Phi_base] at hx
      have h2 : 1 < (outEdges H X v).card := by
        have := outEdges_card_ge_of_min hX hx; have := hr v; omega
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.1 h2
      simp only [outEdges, mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
      refine outCount_ne_one_of_two _ _ _ (Sum.inr (Sum.inr (Sum.inr ⟨e₁, he₁.1⟩)))
        (Sum.inr (Sum.inr (Sum.inr ⟨e₂, he₂.1⟩))) ?_ ?_ (by simp [hne])
      · simp only [adj_base_sub, mem_Phi_sub, not_forall, not_not]
        exact ⟨he₁.2.1, v, he₁.2.1, hx⟩
      · simp only [adj_base_sub, mem_Phi_sub, not_forall, not_not]
        exact ⟨he₂.2.1, v, he₂.2.1, hx⟩
    · by_cases hp : p.1 ∈ X
      · apply outCount_ne_one_of_none
        intro y hy
        rcases y with v | q | q | e <;> simp at hy
        · subst hy; simpa using hp
        · subst hy; simpa using hp
      · exact outCount_ne_one_of_two _ _ _ (Sum.inl p.1) (Sum.inr (Sum.inr (Sum.inl p)))
          (by simp [hp]) (by simp [hp]) (by simp)
    · apply outCount_ne_one_of_none
      intro y hy
      rcases y with v | q | q | e <;> simp at hy
      simp
    · rw [mem_Phi_sub] at hx
      obtain ⟨⟨x, y⟩, he⟩ := e
      have hxy : x ≠ y := by
        intro h; subst h; simp at he
      exact outCount_ne_one_of_two _ _ _ (Sum.inl x) (Sum.inl y)
        ⟨by simp, by simpa using hx x (Sym2.mem_mk_left x y)⟩
        ⟨by simp, by simpa using hx y (Sym2.mem_mk_right x y)⟩ (by simpa using hxy)

end Upper


section Thm1
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

lemma exists_fmin (H : SimpleGraph V) [DecidableRel H.Adj] (r : V → ℕ) :
    ∃ X, IsFMin H r X := by
  obtain ⟨X, -, hX⟩ := exists_min_image (univ : Finset (Finset V)) (fcost H r) univ_nonempty
  exact ⟨X, fun Y => hX Y (mem_univ Y)⟩

lemma fmin_eq {X : Finset V} (hX : IsFMin H r X) : fmin H r = fcost H r X :=
  IsLeast.csInf_eq ⟨⟨X, rfl⟩, by rintro _ ⟨Y, rfl⟩; exact hX Y⟩

lemma fmin_le (X : Finset V) : fmin H r ≤ fcost H r X := by
  obtain ⟨Y, hY⟩ := exists_fmin H r
  rw [fmin_eq hY]; exact hY X

open Classical in
/-- The base part `D ∩ V` of a vertex set of `G(H, r)`. -/
noncomputable def basePart (D : Finset (CV H r)) : Finset V := univ.filter (fun v => (Sum.inl v : CV H r) ∈ D)

lemma mem_basePart (D : Finset (CV H r)) (v : V) : v ∈ basePart D ↔ (Sum.inl v : CV H r) ∈ D := by
  simp [basePart]

lemma card_ge_of_cert {D : Finset (CV H r)} (hD : IsCertDom (corona H r) D) :
    R r + fmin H r ≤ D.card :=
  le_trans (by have := fmin_le (H := H) (r := r) (basePart D); omega)
    (lower_bound' D hD (basePart D) (mem_basePart D))

lemma Phi_injective {X Y : Finset V} (h : Phi H r X = Phi H r Y) : X = Y := by
  ext v
  rw [← mem_Phi_base (H := H) (r := r) X v, ← mem_Phi_base (H := H) (r := r) Y v, h]

theorem reduction_main (hr : ∀ v, 1 ≤ r v) :
    cerNum (corona H r) = R r + fmin H r ∧
    (∀ X, IsFMin H r X → IsMinCertDom (corona H r) (Phi H r X)) ∧
    (∀ D, IsMinCertDom (corona H r) D → ∃ X, IsFMin H r X ∧ Phi H r X = D) ∧
    (∀ X Y, Phi H r X = Phi H r Y → X = Y) := by
  obtain ⟨X₀, hX₀⟩ := exists_fmin H r
  have hmin : ∀ X, IsFMin H r X → IsMinCertDom (corona H r) (Phi H r X) := by
    intro X hX
    refine ⟨Phi_cert_of_min hr hX, fun D' hD' => ?_⟩
    rw [card_Phi, ← fmin_eq hX]; exact card_ge_of_cert hD'
  refine ⟨?_, hmin, ?_, fun X Y h => Phi_injective h⟩
  · apply IsLeast.csInf_eq
    refine ⟨⟨Phi H r X₀, Phi_cert_of_min hr hX₀, by rw [card_Phi, fmin_eq hX₀]⟩, ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact card_ge_of_cert hD
  · intro D hD
    have hsub := Phi_subset_of_cert hD.1 (basePart D) (mem_basePart D)
    have h1 : D.card ≤ R r + fmin H r := by
      have := hD.2 _ (hmin X₀ hX₀).1; rw [card_Phi, ← fmin_eq hX₀] at this; exact this
    have h2 := card_le_card hsub
    rw [card_Phi] at h2
    have h3 := fmin_le (H := H) (r := r) (basePart D)
    have hf : fcost H r (basePart D) = fmin H r := by omega
    refine ⟨basePart D, fun Y => by rw [hf]; exact fmin_le Y, ?_⟩
    exact eq_of_subset_of_card_le hsub (by rw [card_Phi]; omega)

end Thm1

section Deg
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

lemma outEdges_subset_inc (X : Finset V) (v : V) : outEdges H X v ⊆ H.incidenceFinset v := by
  intro e he
  simp only [outEdges, mem_filter, SimpleGraph.mem_edgeFinset] at he
  rw [SimpleGraph.mem_incidenceFinset]
  exact ⟨he.1, he.2.1⟩

lemma outEdges_card_le (X : Finset V) (v : V) : (outEdges H X v).card ≤ H.degree v := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]; exact card_le_card (outEdges_subset_inc X v)

lemma fcost_empty : fcost H r ∅ = H.edgeFinset.card := by
  simp [fcost, fcostB, uncovered]

lemma fcost_le_insert (hdeg : ∀ v, H.degree v ≤ r v + 1) (s : Finset V) (a : V) (ha : a ∉ s) :
    fcost H r s ≤ fcost H r (insert a s) := by
  have h := fcost_erase (H := H) (r := r) (insert a s) a (mem_insert_self a s)
  rw [erase_insert ha] at h
  have := outEdges_card_le (H := H) (insert a s) a
  have := hdeg a
  omega

lemma fcost_empty_le (hdeg : ∀ v, H.degree v ≤ r v + 1) (X : Finset V) :
    fcost H r ∅ ≤ fcost H r X := by
  induction X using Finset.induction_on with
  | empty => exact le_rfl
  | insert a s ha ih => exact ih.trans (fcost_le_insert hdeg s a ha)

lemma outEdges_singleton (v : V) : outEdges H {v} v = H.incidenceFinset v := by
  ext e
  simp only [outEdges, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_incidenceFinset,
    mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2, fun w _ hw => hw⟩

lemma fcost_singleton (v : V) :
    fcost H r {v} + H.degree v = H.edgeFinset.card + (r v + 1) := by
  have h := fcost_erase (H := H) (r := r) {v} v (mem_singleton_self v)
  rw [erase_singleton, outEdges_singleton, SimpleGraph.card_incidenceFinset_eq_degree,
    fcost_empty] at h
  omega

lemma isFMin_empty_iff : IsFMin H r ∅ ↔ ∀ v, H.degree v ≤ r v + 1 := by
  constructor
  · intro h v
    have h1 := h {v}
    have h2 := fcost_singleton (H := H) (r := r) v
    rw [fcost_empty] at h1
    omega
  · intro hdeg Y; exact fcost_empty_le hdeg Y

lemma cond_of_eq_empty (hdeg : ∀ v, H.degree v ≤ r v + 1) {X : Finset V}
    (hX : fcost H r X = fcost H r ∅) :
    (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) := by
  have key : ∀ v ∈ X, outEdges H X v = H.incidenceFinset v ∧ H.degree v = r v + 1 := by
    intro v hv
    have h1 := fcost_erase (H := H) (r := r) X v hv
    have h2 := fcost_empty_le (H := H) (r := r) hdeg (X.erase v)
    have h3 := outEdges_card_le (H := H) X v
    have h4 := hdeg v
    refine ⟨eq_of_subset_of_card_le (outEdges_subset_inc X v) ?_, by omega⟩
    rw [SimpleGraph.card_incidenceFinset_eq_degree]; omega
  refine ⟨fun v hv => (key v hv).2, ?_⟩
  intro u hu w hw huw hadj
  have he : s(u, w) ∈ H.incidenceFinset u := by
    rw [SimpleGraph.mem_incidenceFinset]; exact (SimpleGraph.mem_incidenceSet H u w).2 hadj
  rw [← (key u hu).1] at he
  simp only [outEdges, mem_filter] at he
  exact he.2.2 w (Sym2.mem_mk_right u w) (Ne.symm huw) hw

lemma eq_empty_of_cond {X : Finset V} (hdegX : ∀ v ∈ X, H.degree v = r v + 1)
    (hind : H.IsIndepSet (X : Set V)) : fcost H r X = fcost H r ∅ := by
  induction X using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    have hs : H.IsIndepSet (s : Set V) := hind.mono (by simp)
    rw [← ih (fun v hv => hdegX v (mem_insert_of_mem hv)) hs]
    have h := fcost_erase (H := H) (r := r) (insert a s) a (mem_insert_self a s)
    rw [erase_insert ha] at h
    have hout : outEdges H (insert a s) a = H.incidenceFinset a := by
      apply eq_of_subset_of_card_le (outEdges_subset_inc _ a)
      apply card_le_card
      intro e he
      have he' := he
      rw [SimpleGraph.mem_incidenceFinset] at he'
      obtain ⟨heE, hae⟩ := he'
      simp only [outEdges, mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨heE, hae, fun w hw hwa hwX => ?_⟩
      have hadj : H.Adj a w := by
        have : e = s(a, w) := (Sym2.mem_and_mem_iff hwa.symm).1 ⟨hae, hw⟩
        rw [this] at heE; exact heE
      exact hind (by simp) (by simpa using hwX) (Ne.symm hwa) hadj
    rw [hout, SimpleGraph.card_incidenceFinset_eq_degree, hdegX a (mem_insert_self a s)] at h
    omega

lemma isFMin_iff_cond (hdeg : ∀ v, H.degree v ≤ r v + 1) (X : Finset V) :
    IsFMin H r X ↔ (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) := by
  constructor
  · intro hX
    exact cond_of_eq_empty hdeg (le_antisymm (hX ∅) (fcost_empty_le hdeg X))
  · rintro ⟨h1, h2⟩ Y
    rw [eq_empty_of_cond h1 h2]; exact fcost_empty_le hdeg Y

theorem degree_criterion_main (hr : ∀ v, 1 ≤ r v) :
    (IsMinCertDom (corona H r) (Phi H r ∅) ↔ ∀ v, H.degree v ≤ r v + 1) ∧
    ((∀ v, H.degree v ≤ r v + 1) → ∀ D, IsMinCertDom (corona H r) D ↔
      ∃ X : Finset V, (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) ∧
        D = Phi H r X) ∧
    ((∀ v, H.degree v ≤ r v + 1) →
      ((∀ D, IsMinCertDom (corona H r) D → D = Phi H r ∅) ↔ ∀ v, H.degree v < r v + 1)) := by
  obtain ⟨-, hmin, hall, -⟩ := reduction_main (H := H) hr
  have part2 : (∀ v, H.degree v ≤ r v + 1) → ∀ D, IsMinCertDom (corona H r) D ↔
      ∃ X : Finset V, (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) ∧
        D = Phi H r X := by
    intro hdeg D
    constructor
    · intro hD
      obtain ⟨X, hX, rfl⟩ := hall D hD
      obtain ⟨h1, h2⟩ := (isFMin_iff_cond hdeg X).1 hX
      exact ⟨X, h1, h2, rfl⟩
    · rintro ⟨X, h1, h2, rfl⟩
      exact hmin X ((isFMin_iff_cond hdeg X).2 ⟨h1, h2⟩)
  refine ⟨?_, part2, ?_⟩
  · constructor
    · intro h
      obtain ⟨X, hX, hXe⟩ := hall _ h
      rw [Phi_injective hXe] at hX
      exact isFMin_empty_iff.1 hX
    · intro hdeg; exact hmin ∅ (isFMin_empty_iff.2 hdeg)
  · intro hdeg
    constructor
    · intro h v
      by_contra hv
      have hv' : H.degree v = r v + 1 := le_antisymm (hdeg v) (not_lt.1 hv)
      have hD := (part2 hdeg (Phi H r {v})).2 ⟨{v}, by simpa using hv', by simp, rfl⟩
      have := Phi_injective (h _ hD)
      simp at this
    · intro hlt D hD
      obtain ⟨X, h1, -, rfl⟩ := (part2 hdeg D).1 hD
      have : X = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro v hv; have := h1 v hv; have := hlt v; omega
      rw [this]

end Deg

section Hard
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

/-- Weak duality: a simple `b`-matching is no larger than `f_b(X)`. -/
theorem weak_duality_main (b : V → ℕ) (M : Finset (Sym2 V)) (hM : IsBMatching H b M)
    (X : Finset V) : M.card ≤ fcostB H b X := by
  have hsub : M ⊆ uncovered H X ∪ X.biUnion (fun v => M.filter (fun e => v ∈ e)) := by
    intro e he
    by_cases h : ∃ v ∈ X, v ∈ e
    · obtain ⟨v, hv, hve⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨he, hve⟩⟩)
    · refine mem_union_left _ ?_
      simp only [uncovered, mem_filter]
      exact ⟨hM.1 he, fun v hve hvX => h ⟨v, hvX, hve⟩⟩
  calc M.card ≤ _ := card_le_card hsub
    _ ≤ (uncovered H X).card + (X.biUnion (fun v => M.filter (fun e => v ∈ e))).card :=
        card_union_le _ _
    _ ≤ (uncovered H X).card + ∑ v ∈ X, b v :=
        Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun v _ => hM.2 v)) _
    _ = fcostB H b X := by rw [fcostB, Nat.add_comm]

lemma outEdges_eq_of_indep {X : Finset V} {a : V} (hind : H.IsIndepSet (X : Set V)) (ha : a ∈ X) :
    outEdges H X a = H.incidenceFinset a := by
  apply eq_of_subset_of_card_le (outEdges_subset_inc _ a)
  apply card_le_card
  intro e he
  rw [SimpleGraph.mem_incidenceFinset] at he
  obtain ⟨heE, hae⟩ := he
  simp only [outEdges, mem_filter, SimpleGraph.mem_edgeFinset]
  refine ⟨heE, hae, fun w hw hwa hwX => ?_⟩
  have hadj : H.Adj a w := by
    have : e = s(a, w) := (Sym2.mem_and_mem_iff hwa.symm).1 ⟨hae, hw⟩
    rw [this] at heE; exact heE
  exact hind (by simpa using ha) (by simpa using hwX) (Ne.symm hwa) hadj

lemma indep_cost (hb : ∀ v, H.degree v = r v + 2) {I : Finset V}
    (hI : H.IsIndepSet (I : Set V)) : fcost H r I + I.card = H.edgeFinset.card := by
  induction I using Finset.induction_on with
  | empty => simp [fcost_empty]
  | insert a s ha ih =>
    have hs : H.IsIndepSet (s : Set V) := hI.mono (by simp)
    have h := fcost_erase (H := H) (r := r) (insert a s) a (mem_insert_self a s)
    rw [erase_insert ha, outEdges_eq_of_indep hI (mem_insert_self a s),
      SimpleGraph.card_incidenceFinset_eq_degree, hb a] at h
    have := ih hs
    rw [card_insert_of_notMem ha]
    omega

lemma erase_le_of_adj (hb : ∀ v, H.degree v = r v + 2) {X : Finset V} {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (hadj : H.Adj v u) : fcost H r (X.erase v) ≤ fcost H r X := by
  have h := fcost_erase (H := H) (r := r) X v hv
  have hlt : (outEdges H X v).card < H.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    apply card_lt_card
    refine ⟨outEdges_subset_inc X v, fun hsub => ?_⟩
    have he : s(v, u) ∈ H.incidenceFinset v := by
      rw [SimpleGraph.mem_incidenceFinset]; exact (SimpleGraph.mem_incidenceSet H v u).2 hadj
    have := hsub he
    simp only [outEdges, mem_filter] at this
    exact this.2.2 u (Sym2.mem_mk_right v u) (H.ne_of_adj hadj).symm hu
  have := hb v
  omega

lemma cost_ge (hb : ∀ v, H.degree v = r v + 2) (X : Finset V) :
    H.edgeFinset.card ≤ fcost H r X + H.indepNum := by
  induction X using Finset.strongInduction with
  | H X ih =>
    by_cases hind : H.IsIndepSet (X : Set V)
    · have h1 := indep_cost hb hind
      have h2 := hind.card_le_indepNum
      omega
    · rw [SimpleGraph.isIndepSet_iff] at hind
      simp only [Set.Pairwise, not_forall, not_not, mem_coe] at hind
      obtain ⟨u, hu, v, hv, -, hadj⟩ := hind
      have h1 := ih (X.erase v) (erase_ssubset hv)
      have h2 := erase_le_of_adj hb hu hv hadj.symm
      omega

theorem hardness_main (h3 : ∀ v, 3 ≤ H.degree v) (hr : ∀ v, r v = H.degree v - 2) :
    cerNum (corona H r) + H.indepNum = R r + H.edgeFinset.card := by
  have hb : ∀ v, H.degree v = r v + 2 := fun v => by have := h3 v; have := hr v; omega
  have hr1 : ∀ v, 1 ≤ r v := fun v => by have := h3 v; have := hr v; omega
  obtain ⟨hcer, -⟩ := reduction_main (H := H) hr1
  obtain ⟨I, hI⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := H)
  have e1 := indep_cost hb hI.isIndepSet
  rw [hI.card_eq] at e1
  obtain ⟨X, hX⟩ := exists_fmin H r
  have e2 := cost_ge hb X
  have e3 := fmin_eq hX
  have e4 := hX I
  rw [hcer]
  omega

end Hard

section Counting
variable {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]

@[simp] lemma leafExt_adj_inl_inl (u v : V) :
    (leafExt Q).Adj (Sum.inl u) (Sum.inl v) ↔ Q.Adj u v := by
  simp only [leafExt, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨Q.ne_of_adj h, Or.inl h⟩

@[simp] lemma leafExt_adj_inl_inr (u : V) (p : V × Fin 2) :
    (leafExt Q).Adj (Sum.inl u) (Sum.inr p) ↔ p.1 = u := by
  simp [leafExt, SimpleGraph.fromRel_adj]

@[simp] lemma leafExt_adj_inr_inl (u : V) (p : V × Fin 2) :
    (leafExt Q).Adj (Sum.inr p) (Sum.inl u) ↔ p.1 = u := by
  rw [SimpleGraph.adj_comm]; exact leafExt_adj_inl_inr Q u p

@[simp] lemma leafExt_not_adj_inr_inr (p q : V × Fin 2) :
    ¬ (leafExt Q).Adj (Sum.inr p) (Sum.inr q) := by
  simp [leafExt, SimpleGraph.fromRel_adj]

variable [DecidableRel (leafExt Q).Adj]

lemma leafExt_degree_inl (v : V) : (leafExt Q).degree (Sum.inl v) = Q.degree v + 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Function.Injective (fun i : Fin 2 => (Sum.inr (v, i) : V ⊕ (V × Fin 2))) := by
    intro i j h; simpa using h
  have : (leafExt Q).neighborFinset (Sum.inl v) =
      (Q.neighborFinset v).map Function.Embedding.inl ∪ (univ : Finset (Fin 2)).map ⟨_, hinj⟩ := by
    ext x
    rcases x with u | ⟨w, i⟩
    · simp
    · simp only [SimpleGraph.mem_neighborFinset, leafExt_adj_inl_inr, mem_union, mem_map,
        Function.Embedding.inl_apply, reduceCtorEq, and_false, exists_false, mem_univ,
        Function.Embedding.coeFn_mk, Sum.inr.injEq, Prod.mk.injEq, true_and, false_or]
      constructor
      · rintro rfl; exact ⟨i, rfl, rfl⟩
      · rintro ⟨j, rfl, rfl⟩; rfl
  rw [this, card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro x h1 h2; simp at h1 h2; obtain ⟨_, _, rfl⟩ := h1; simp at h2

lemma leafExt_degree_inr (p : V × Fin 2) : (leafExt Q).degree (Sum.inr p) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (leafExt Q).neighborFinset (Sum.inr p) = {Sum.inl p.1} := by
    ext x
    rcases x with u | q
    · simp [eq_comm]
    · simp
  rw [this, card_singleton]

lemma leafExt_cond_iff (X : Finset (V ⊕ (V × Fin 2))) :
    ((∀ x ∈ X, (leafExt Q).degree x = leafExtR Q x + 1) ∧ (leafExt Q).IsIndepSet (X : Set _)) ↔
    ∃ S : Finset V, Q.IsIndepSet (S : Set V) ∧ X = S.map Function.Embedding.inl := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨univ.filter (fun v => Sum.inl v ∈ X), ?_, ?_⟩
    · intro u hu v hv huv hadj
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
      exact h2 hu hv (by simpa using huv) (by simpa using hadj)
    · ext x
      rcases x with v | p
      · simp
      · simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, iff_false]
        intro hp
        have := h1 _ hp
        rw [leafExt_degree_inr] at this
        simp [leafExtR] at this
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [mem_map, Function.Embedding.inl_apply] at hx
      obtain ⟨v, -, rfl⟩ := hx
      rw [leafExt_degree_inl]; simp [leafExtR]
    · intro x hx y hy hxy hadj
      simp only [coe_map, Function.Embedding.inl_apply, Set.mem_image, mem_coe] at hx hy
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact hS hu hv (by simpa using hxy) (by simpa using hadj)

end Counting

open Classical in
theorem counting_main {V : Type*} [Fintype V] [DecidableEq V] (Q : SimpleGraph V)
    [DecidableRel Q.Adj] :
    minCertCount (corona (leafExt Q) (leafExtR Q)) =
      (univ.filter (fun S : Finset V => Q.IsIndepSet (S : Set V))).card := by
  have hr : ∀ x, 1 ≤ leafExtR Q x := by
    intro x; rcases x with v | p <;> simp [leafExtR]
  have hdeg : ∀ x, (leafExt Q).degree x ≤ leafExtR Q x + 1 := by
    intro x; rcases x with v | p
    · rw [leafExt_degree_inl]; simp [leafExtR]
    · rw [leafExt_degree_inr]; simp [leafExtR]
  have h2 := (degree_criterion_main (H := leafExt Q) hr).2.1 hdeg
  unfold minCertCount
  have hset : univ.filter (fun D => IsMinCertDom (corona (leafExt Q) (leafExtR Q)) D) =
      (univ.filter (fun S : Finset V => Q.IsIndepSet (S : Set V))).image
        (fun S => Phi (leafExt Q) (leafExtR Q) (S.map Function.Embedding.inl)) := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_image]
    rw [h2 D]
    constructor
    · rintro ⟨X, hX1, hX2, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (leafExt_cond_iff Q X).1 ⟨hX1, hX2⟩
      exact ⟨S, hS, rfl⟩
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨h1, h2⟩ := (leafExt_cond_iff Q _).2 ⟨S, hS, rfl⟩
      exact ⟨_, h1, h2, rfl⟩
  rw [hset, card_image_of_injective]
  intro S T h
  have := Phi_injective h
  exact map_injective _ this

section Ordinary
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

lemma dom_upper (hr : ∀ v, 1 ≤ r v) (C : Finset V) (hC : IsVertexCover H C) :
    IsDominating (corona H r) (C.disjSum (univ.disjSum ∅) : Finset (CV H r)) := by
  intro x hx
  rcases x with v | p | p | e
  · exact ⟨Sum.inr (Sum.inl ⟨v, ⟨0, hr v⟩⟩), by simp, by simp⟩
  · simp at hx
  · exact ⟨Sum.inr (Sum.inl p), by simp, by simp⟩
  · obtain ⟨v, hvC, hve⟩ := hC e e.2
    exact ⟨Sum.inl v, by simpa using hvC, by simpa using hve⟩

lemma card_univ_arms : (univ : Finset (Σ v, Fin (r v))).card = R r := by
  simp [R, card_univ, Fintype.card_sigma]

lemma coverNum_le {C : Finset V} (hC : IsVertexCover H C) : coverNum H ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma dom_lower (D : Finset (CV H r)) (hD : IsDominating (corona H r) D) :
    R r + coverNum H ≤ D.card := by
  have hcard : D.card = D.toLeft.card + (D.toRight.toLeft.card +
      (D.toRight.toRight.toLeft.card + D.toRight.toRight.toRight.card)) := by
    rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight, card_toLeft_add_card_toRight]
  have hR : R r ≤ D.toRight.toLeft.card + D.toRight.toRight.toLeft.card := by
    rw [← card_univ_arms]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro p _
    by_cases hl : (Sum.inr (Sum.inr (Sum.inl p)) : CV H r) ∈ D
    · exact mem_union_right _ (by simpa [mem_toLeft, mem_toRight] using hl)
    · obtain ⟨y, hy, hadj⟩ := hD _ hl
      rcases y with v | q | q | e <;> simp at hadj
      subst hadj
      exact mem_union_left _ (by simpa [mem_toLeft, mem_toRight] using hy)
  have hcov : IsVertexCover H (D.toLeft ∪
      D.toRight.toRight.toRight.image (fun e : H.edgeSet => (e : Sym2 V).out.1)) := by
    intro e he
    by_cases hw : (Sum.inr (Sum.inr (Sum.inr ⟨e, he⟩)) : CV H r) ∈ D
    · refine ⟨_, mem_union_right _ (mem_image.2 ⟨⟨e, he⟩, by simpa [mem_toRight] using hw, rfl⟩),
        Sym2.out_fst_mem e⟩
    · obtain ⟨y, hy, hadj⟩ := hD _ hw
      rcases y with v | q | q | e' <;> simp at hadj
      exact ⟨v, mem_union_left _ (by simpa [mem_toLeft] using hy), hadj⟩
  have h1 := coverNum_le hcov
  have h2 := card_union_le D.toLeft
    (D.toRight.toRight.toRight.image (fun e : H.edgeSet => (e : Sym2 V).out.1))
  have h3 := card_image_le (s := D.toRight.toRight.toRight)
    (f := fun e : H.edgeSet => (e : Sym2 V).out.1)
  omega

lemma exists_min_cover (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ C, IsVertexCover H C ∧ C.card = coverNum H := by
  have hne : {k | ∃ C : Finset V, IsVertexCover H C ∧ C.card = k}.Nonempty :=
    ⟨_, univ, fun e _ => ⟨e.out.1, mem_univ _, Sym2.out_fst_mem e⟩, rfl⟩
  exact Nat.sInf_mem hne

theorem ordinary_main (hr : ∀ v, 1 ≤ r v) : domNum (corona H r) = R r + coverNum H := by
  obtain ⟨C, hC, hCc⟩ := exists_min_cover H
  have hcard : (C.disjSum (univ.disjSum ∅) : Finset (CV H r)).card = R r + coverNum H := by
    rw [card_disjSum, card_disjSum, card_univ_arms, card_empty, hCc]; ring
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, dom_upper hr C hC, hcard⟩
  · exact le_csInf ⟨_, _, dom_upper hr C hC, rfl⟩ (by rintro _ ⟨D, hD, rfl⟩; exact dom_lower D hD)

lemma cover_le (X : Finset V) : coverNum H ≤ X.card + (uncovered H X).card := by
  have hcov : IsVertexCover H (X ∪ (uncovered H X).image (fun e => e.out.1)) := by
    intro e he
    by_cases h : ∃ v ∈ X, v ∈ e
    · obtain ⟨v, hv, hve⟩ := h; exact ⟨v, mem_union_left _ hv, hve⟩
    · refine ⟨e.out.1, mem_union_right _ (mem_image.2 ⟨e, ?_, rfl⟩), Sym2.out_fst_mem e⟩
      simp only [uncovered, mem_filter, SimpleGraph.mem_edgeFinset]
      exact ⟨he, fun v hve hvX => h ⟨v, hvX, hve⟩⟩
  exact (coverNum_le hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))

lemma fcost_ge_two (hr : ∀ v, 1 ≤ r v) (X : Finset V) :
    2 * X.card + (uncovered H X).card ≤ fcost H r X := by
  simp only [fcost, fcostB]
  have : ∑ v ∈ X, 2 ≤ ∑ v ∈ X, (r v + 1) := sum_le_sum fun v _ => by have := hr v; omega
  simp only [sum_const, smul_eq_mul] at this
  omega

lemma fcostB_one (X : Finset V) :
    fcostB H (fun _ => 1) X = X.card + (uncovered H X).card := by
  simp [fcostB]

lemma uncovered_of_cover {C : Finset V} (hC : IsVertexCover H C) : uncovered H C = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro e he
  simp only [uncovered, mem_filter, SimpleGraph.mem_edgeFinset] at he
  obtain ⟨v, hvC, hve⟩ := hC e he.1
  exact he.2 v hve hvC

theorem equality_main (hr : ∀ v, 1 ≤ r v) :
    (domNum (corona H r) = cerNum (corona H r) ↔
      ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂) ∧
    (domNum (corona H r) = cerNum (corona H r) →
      ∀ D, IsMinCertDom (corona H r) D ↔ D = Phi H r ∅) := by
  obtain ⟨hcer, hmin, hall, -⟩ := reduction_main (H := H) hr
  have hdom := ordinary_main (H := H) hr
  have key : domNum (corona H r) = cerNum (corona H r) ↔ coverNum H = fmin H r := by
    rw [hcer, hdom]; omega
  -- consequences of the matching condition
  have fromP : (∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂) →
      ∀ X, H.edgeFinset.card ≤ X.card + (uncovered H X).card := by
    intro hP X
    have hM : IsBMatching H (fun _ => 1) H.edgeFinset := by
      refine ⟨subset_rfl, fun v => card_le_one.2 fun a ha b hb => ?_⟩
      by_contra hab
      simp only [mem_filter, SimpleGraph.mem_edgeFinset] at ha hb
      exact hP a ha.1 b hb.1 hab v ha.2 hb.2
    have := weak_duality_main (H := H) _ _ hM X
    rwa [fcostB_one] at this
  have hP_iff : coverNum H = fmin H r ↔
      ∀ e₁ ∈ H.edgeSet, ∀ e₂ ∈ H.edgeSet, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂ := by
    constructor
    · intro h
      by_contra hP
      push Not at hP
      obtain ⟨e₁, he₁, e₂, he₂, hne, v, hv₁, hv₂⟩ := hP
      obtain ⟨X, hX⟩ := exists_fmin H r
      rw [fmin_eq hX] at h
      by_cases hX0 : X = ∅
      · subst hX0
        rw [fcost_empty] at h
        have he₁' : e₁ ∈ H.edgeFinset := by simpa using he₁
        have he₂' : e₂ ∈ (H.edgeFinset.erase e₁) := by simpa [hne.symm] using he₂
        have hcov : IsVertexCover H
            (insert v (((H.edgeFinset.erase e₁).erase e₂).image (fun e => e.out.1))) := by
          intro e he
          by_cases h1 : e = e₁
          · exact ⟨v, mem_insert_self _ _, h1 ▸ hv₁⟩
          by_cases h2 : e = e₂
          · exact ⟨v, mem_insert_self _ _, h2 ▸ hv₂⟩
          refine ⟨e.out.1, mem_insert_of_mem (mem_image.2 ⟨e, ?_, rfl⟩), Sym2.out_fst_mem e⟩
          simp [h1, h2, he]
        have c1 := coverNum_le hcov
        have c2 := card_insert_le v (((H.edgeFinset.erase e₁).erase e₂).image (fun e => e.out.1))
        have c3 := card_image_le (s := (H.edgeFinset.erase e₁).erase e₂) (f := fun e => e.out.1)
        have c4 := card_erase_of_mem he₂'
        have c5 := card_erase_of_mem he₁'
        have c6 : 0 < (H.edgeFinset.erase e₁).card := card_pos.2 ⟨e₂, he₂'⟩
        omega
      · have c1 := cover_le (H := H) X
        have c2 := fcost_ge_two (H := H) hr X
        have c3 : 0 < X.card := card_pos.2 (nonempty_iff_ne_empty.2 hX0)
        omega
    · intro hP
      obtain ⟨C, hC, hCc⟩ := exists_min_cover H
      have t1 : H.edgeFinset.card ≤ coverNum H := by
        have := fromP hP C
        rw [uncovered_of_cover hC, card_empty, add_zero] at this
        omega
      have t2 := cover_le (H := H) (∅ : Finset V)
      simp only [card_empty, uncovered, filter_true_of_mem (fun e _ => fun v _ h => notMem_empty v h),
        zero_add] at t2
      obtain ⟨X, hX⟩ := exists_fmin H r
      rw [fmin_eq hX]
      have t3 := fromP hP X
      have t4 := fcost_ge_two (H := H) hr X
      have t5 := hX ∅
      rw [fcost_empty] at t5
      omega
  refine ⟨key.trans hP_iff, fun heq D => ?_⟩
  have hP := hP_iff.1 (key.1 heq)
  have hE : ∀ X, H.edgeFinset.card + X.card ≤ fcost H r X := fun X => by
    have := fromP hP X; have := fcost_ge_two (H := H) hr X; omega
  constructor
  · intro hD
    obtain ⟨X, hX, rfl⟩ := hall D hD
    have h1 := hX ∅
    have h2 := hE X
    rw [fcost_empty] at h1
    have : X = ∅ := card_eq_zero.1 (by omega)
    rw [this]
  · rintro rfl
    exact hmin ∅ fun Y => by rw [fcost_empty]; have := hE Y; omega

end Ordinary

section CountGeneral
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
  {r : V → ℕ}

open Classical in
/-- Under `r ≥ 1`, `M_cer(G(H, r))` is the number of minimisers of `f`. -/
theorem minCertCount_eq (hr : ∀ v, 1 ≤ r v) :
    minCertCount (corona H r) = (univ.filter (fun X => IsFMin H r X)).card := by
  obtain ⟨-, hmin, hall, -⟩ := reduction_main (H := H) hr
  unfold minCertCount
  have hset : univ.filter (fun D => IsMinCertDom (corona H r) D) =
      (univ.filter (fun X => IsFMin H r X)).image (Phi H r) := by
    ext D
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hD; exact hall D hD
    · rintro ⟨X, hX, rfl⟩; exact hmin X hX
  rw [hset, card_image_of_injective _ (fun X Y h => Phi_injective h)]

end CountGeneral

section Top
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma card_uncovered_top (X : Finset V) :
    (uncovered (⊤ : SimpleGraph V) X).card = (Xᶜ).card.choose 2 := by
  have hmap : uncovered (⊤ : SimpleGraph V) X =
      (⊤ : SimpleGraph {v // v ∉ X}).edgeFinset.map
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      constructor
      · intro h
        simp only [uncovered, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.top_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at h
        obtain ⟨hab, ha, hb⟩ := h
        refine mem_map.2 ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, by simp⟩
        simp [hab]
      · intro h
        obtain ⟨e', he', hm⟩ := mem_map.1 h
        induction e' using Sym2.ind with
        | h a' b' =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.top_adj] at he'
          simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at hm
          rw [← hm]
          simp only [uncovered, mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.top_adj, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
          exact ⟨fun h => he' (Subtype.ext h), a'.2, b'.2⟩
  rw [hmap, card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  congr 1
  rw [Fintype.card_subtype]
  congr 1
  ext v; simp

end Top

section Complete

lemma choose_two_aux (m : ℕ) : 2 * m ≤ m.choose 2 + 3 ∧ (2 * m = m.choose 2 + 3 ↔ m = 2 ∨ m = 3) := by
  rcases Nat.lt_or_ge m 4 with hm | hm
  · interval_cases m <;> simp [Nat.choose]
  · have h1 : 4 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right _ hm
    have h2 : (2 * m - 2) * 2 ≤ m * (m - 1) := by
      have : (2 * m - 2) * 2 = 4 * (m - 1) := by omega
      omega
    have h3 : 2 * m - 2 ≤ m.choose 2 := by
      rw [Nat.choose_two_right]; exact (Nat.le_div_iff_mul_le (by norm_num)).2 h2
    refine ⟨by omega, ?_⟩
    constructor
    · intro h; omega
    · rintro (rfl | rfl) <;> omega

lemma fcost_top (n : ℕ) (X : Finset (Fin n)) :
    fcost (⊤ : SimpleGraph (Fin n)) (fun _ => 1) X = 2 * X.card + (n - X.card).choose 2 := by
  simp only [fcost, fcostB, card_uncovered_top, card_compl, Fintype.card_fin, sum_const,
    smul_eq_mul]
  ring

lemma fcost_top_ge (n : ℕ) (hn : 3 ≤ n) (X : Finset (Fin n)) :
    2 * n - 3 ≤ fcost (⊤ : SimpleGraph (Fin n)) (fun _ => 1) X ∧
    (fcost (⊤ : SimpleGraph (Fin n)) (fun _ => 1) X = 2 * n - 3 ↔
      X.card = n - 2 ∨ X.card = n - 3) := by
  rw [fcost_top]
  have hX : X.card ≤ n := by simpa using card_le_univ X
  obtain ⟨a1, a2⟩ := choose_two_aux (n - X.card)
  refine ⟨by omega, ?_⟩
  constructor
  · intro h
    have := a2.1 (by omega)
    omega
  · intro h
    have := a2.2 (by omega)
    omega

lemma isFMin_top_iff (n : ℕ) (hn : 3 ≤ n) (X : Finset (Fin n)) :
    IsFMin (⊤ : SimpleGraph (Fin n)) (fun _ => 1) X ↔ X.card = n - 2 ∨ X.card = n - 3 := by
  obtain ⟨W, hW⟩ := (powersetCard_nonempty (n := n - 2) (s := (univ : Finset (Fin n)))).2
    (by simp)
  have hWc : W.card = n - 2 := (mem_powersetCard.1 hW).2
  have hfW := (fcost_top_ge n hn W).2.2 (Or.inl hWc)
  constructor
  · intro h
    have h1 := h W
    have h2 := (fcost_top_ge n hn X).1
    exact (fcost_top_ge n hn X).2.1 (by omega)
  · intro h Y
    rw [(fcost_top_ge n hn X).2.2 h]
    exact (fcost_top_ge n hn Y).1

theorem complete_cer_count (n : ℕ) (hn : 3 ≤ n) :
    cerNum (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = 3 * n - 3 ∧
    minCertCount (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = n.choose 2 + n.choose 3 := by
  have hr : ∀ v : Fin n, 1 ≤ (fun _ => 1) v := fun _ => le_rfl
  obtain ⟨hcer, -⟩ := reduction_main (H := (⊤ : SimpleGraph (Fin n))) hr
  obtain ⟨X, hX⟩ := exists_fmin (⊤ : SimpleGraph (Fin n)) (fun _ => 1)
  have hfX := (fcost_top_ge n hn X).2.2 ((isFMin_top_iff n hn X).1 hX)
  refine ⟨?_, ?_⟩
  · rw [hcer, fmin_eq hX, hfX]
    simp only [R, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  · classical
    rw [minCertCount_eq hr]
    have hset : univ.filter (fun X => IsFMin (⊤ : SimpleGraph (Fin n)) (fun _ => 1) X) =
        powersetCard (n - 2) univ ∪ powersetCard (n - 3) univ := by
      ext Y
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_powersetCard, subset_univ]
      exact isFMin_top_iff n hn Y
    rw [hset, card_union_of_disjoint]
    · simp only [card_powersetCard, card_univ, Fintype.card_fin]
      rw [Nat.choose_symm (by omega), Nat.choose_symm (by omega)]
    · rw [disjoint_left]
      intro Y h1 h2
      rw [mem_powersetCard] at h1 h2
      omega

end Complete

section TwoMatching

lemma sum_incidence_two {n : ℕ} (M : Finset (Sym2 (Fin n)))
    (hM : M ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    ∑ v : Fin n, (M.filter (fun e => v ∈ e)).card = 2 * M.card := by
  simp only [card_filter]
  rw [sum_comm]
  have : ∀ e ∈ M, (∑ v : Fin n, if v ∈ e then 1 else 0) = 2 := by
    intro e he
    have he' := hM he
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
      rw [← card_filter]
      have : (univ : Finset (Fin n)).filter (fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [this, card_pair he']
  rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]

/-- The successor on `Fin n` modulo `n`. -/
def nxt {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

lemma nxt_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (nxt hn i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  simp only [nxt]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self]

lemma nxt_injective {n : ℕ} (hn : 0 < n) : Function.Injective (nxt hn) := by
  intro i j h
  have := congrArg Fin.val h
  rw [nxt_val, nxt_val] at this
  ext; split_ifs at this <;> omega

theorem bMatch_top_two (n : ℕ) (hn : 3 ≤ n) :
    bMatchNum (⊤ : SimpleGraph (Fin n)) (fun _ => 2) = n := by
  have h0 : 0 < n := by omega
  have hbound : ∀ k ∈ {k | ∃ M : Finset (Sym2 (Fin n)),
      IsBMatching (⊤ : SimpleGraph (Fin n)) (fun _ => 2) M ∧ M.card = k}, k ≤ n := by
    rintro _ ⟨M, hM, rfl⟩
    have h1 := sum_incidence_two M hM.1
    have h2 : ∑ v : Fin n, (M.filter (fun e => v ∈ e)).card ≤ ∑ _v : Fin n, 2 :=
      sum_le_sum fun v _ => hM.2 v
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  let f : Fin n → Sym2 (Fin n) := fun i => s(i, nxt h0 i)
  have hf : Function.Injective f := by
    intro i j h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have a1 := congrArg Fin.val h1
      have a2 := congrArg Fin.val h2
      rw [nxt_val] at a1 a2
      split_ifs at a1 a2 <;> omega
  have hmem : ∃ M : Finset (Sym2 (Fin n)),
      IsBMatching (⊤ : SimpleGraph (Fin n)) (fun _ => 2) M ∧ M.card = n := by
    refine ⟨univ.image f, ⟨?_, fun v => ?_⟩, by rw [card_image_of_injective _ hf]; simp⟩
    · intro e he
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      simp only [f, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      intro h
      have := congrArg Fin.val h
      rw [nxt_val] at this
      split_ifs at this <;> omega
    · have hsub : (univ.image f).filter (fun e => v ∈ e) ⊆
          ((univ.filter (fun i => i = v)) ∪ (univ.filter (fun i => nxt h0 i = v))).image f := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_filter.1 he
        obtain ⟨i, -, rfl⟩ := mem_image.1 he1
        simp only [f, Sym2.mem_iff] at he2
        refine mem_image.2 ⟨i, ?_, rfl⟩
        rcases he2 with h | h <;> simp [h]
      have c1 := card_le_card hsub
      have c2 := card_image_le (s := (univ.filter (fun i => i = v)) ∪
        (univ.filter (fun i => nxt h0 i = v))) (f := f)
      have c3 := card_union_le (univ.filter (fun i : Fin n => i = v))
        (univ.filter (fun i => nxt h0 i = v))
      have c4 : (univ.filter (fun i : Fin n => i = v)).card ≤ 1 :=
        card_le_one.2 fun a ha b hb => by
          simp only [mem_filter] at ha hb; rw [ha.2, hb.2]
      have c5 : (univ.filter (fun i => nxt h0 i = v)).card ≤ 1 :=
        card_le_one.2 fun a ha b hb => by
          simp only [mem_filter] at ha hb; exact nxt_injective h0 (ha.2.trans hb.2.symm)
      show _ ≤ 2
      omega
  apply le_antisymm
  · exact csSup_le ⟨n, hmem⟩ hbound
  · exact le_csSup ⟨n, hbound⟩ hmem

theorem complete_main (n : ℕ) (hn : 3 ≤ n) :
    cerNum (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = 3 * n - 3 ∧
    minCertCount (corona (⊤ : SimpleGraph (Fin n)) (fun _ => 1)) = n.choose 2 + n.choose 3 ∧
    bMatchNum (⊤ : SimpleGraph (Fin n)) (fun _ => 2) = n :=
  ⟨(complete_cer_count n hn).1, (complete_cer_count n hn).2, bMatch_top_two n hn⟩

end TwoMatching

section Fib

/-- No two consecutive naturals. -/
def NoConsec (Y : Finset ℕ) : Prop := ∀ x ∈ Y, x + 1 ∉ Y

instance (Y : Finset ℕ) : Decidable (NoConsec Y) := by unfold NoConsec; infer_instance

/-- Subsets of `[a, a + m)` with no two consecutive elements. -/
def ncSets (a m : ℕ) : Finset (Finset ℕ) := (Ico a (a + m)).powerset.filter NoConsec

lemma ncSets_succ_succ (a m : ℕ) :
    ncSets a (m + 2) = ncSets a (m + 1) ∪ (ncSets a m).image (insert (a + m + 1)) := by
  ext Y
  simp only [ncSets, mem_union, mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hY, hnc⟩
    by_cases ht : a + m + 1 ∈ Y
    · right
      refine ⟨Y.erase (a + m + 1), ⟨?_, ?_⟩, insert_erase ht⟩
      · intro x hx
        have hx1 := mem_of_mem_erase hx
        have hne := ne_of_mem_erase hx
        have := mem_Ico.1 (hY hx1)
        have hxm : x ≠ a + m := by
          rintro rfl; exact hnc _ hx1 ht
        exact mem_Ico.2 ⟨this.1, by omega⟩
      · intro x hx hx'
        exact hnc x (mem_of_mem_erase hx) (mem_of_mem_erase hx')
    · left
      refine ⟨fun x hx => ?_, hnc⟩
      have := mem_Ico.1 (hY hx)
      have hne : x ≠ a + m + 1 := by rintro rfl; exact ht hx
      exact mem_Ico.2 ⟨this.1, by omega⟩
  · rintro (⟨hY, hnc⟩ | ⟨Z, ⟨hZ, hnc⟩, rfl⟩)
    · exact ⟨hY.trans (Ico_subset_Ico_right (by omega)), hnc⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_Ico.2 ⟨by omega, by omega⟩
        · have := mem_Ico.1 (hZ hx); exact mem_Ico.2 ⟨this.1, by omega⟩
      · intro x hx hx1
        rw [mem_insert] at hx hx1
        rcases hx with rfl | hx
        · rcases hx1 with h | h
          · omega
          · have := mem_Ico.1 (hZ h); omega
        · rcases hx1 with h | h
          · have := mem_Ico.1 (hZ hx)
            have hm : x = a + m := by omega
            subst hm
            have := mem_Ico.1 (hZ hx); omega
          · exact hnc x hx h

lemma card_ncSets (a m : ℕ) : (ncSets a m).card = Nat.fib (m + 2) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ =>
      have : ncSets a 0 = {∅} := by
        ext Y
        simp only [ncSets, add_zero, Ico_self, powerset_empty, mem_filter, mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro rfl; exact ⟨rfl, fun x hx => absurd hx (notMem_empty x)⟩
      rw [this, card_singleton]; rfl
    | 1, _ =>
      have : ncSets a 1 = {∅, {a}} := by
        ext Y
        simp only [ncSets, mem_filter, mem_powerset, mem_insert, mem_singleton, Nat.Ico_succ_singleton]
        constructor
        · rintro ⟨h, -⟩; exact subset_singleton_iff.1 h
        · rintro (rfl | rfl)
          · exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩
          · exact ⟨subset_rfl, fun x hx hx1 => by simp at hx hx1; omega⟩
      rw [this, card_pair (by simp)]; decide
    | m + 2, ih =>
      rw [ncSets_succ_succ, card_union_of_disjoint, card_image_of_injOn, ih (m + 1) (by omega),
        ih m (by omega), Nat.fib_add_two (n := m + 2)]
      · ring_nf
      · intro Y hY Z hZ h
        simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq, ncSets] at hY hZ
        have h1 : a + m + 1 ∉ Y := fun h' => by have := mem_Ico.1 (hY.1 h'); omega
        have h2 : a + m + 1 ∉ Z := fun h' => by have := mem_Ico.1 (hZ.1 h'); omega
        rw [← erase_insert h1, ← erase_insert h2, h]
      · rw [disjoint_left]
        intro Y hY hY2
        obtain ⟨Z, -, rfl⟩ := mem_image.1 hY2
        simp only [ncSets, mem_filter, mem_powerset] at hY
        have := mem_Ico.1 (hY.1 (mem_insert_self _ _)); omega


lemma card_fin_transfer (n : ℕ) (P : Finset (Fin n) → Prop) [DecidablePred P]
    (T : Finset (Finset ℕ)) (hT : ∀ Y ∈ T, Y ⊆ range n)
    (h : ∀ X, P X ↔ X.map Fin.valEmbedding ∈ T) : (univ.filter P).card = T.card := by
  refine card_bij (fun X _ => X.map Fin.valEmbedding) (fun X hX => (h X).1 (mem_filter.1 hX).2)
    (fun X _ Y _ hXY => map_injective _ hXY) ?_
  intro Y hY
  have hmap : (univ.filter (fun i : Fin n => i.val ∈ Y)).map Fin.valEmbedding = Y := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, mem_range.1 (hT Y hY hx)⟩, hx, rfl⟩
  exact ⟨_, mem_filter.2 ⟨mem_univ _, (h _).2 (by rw [hmap]; exact hY)⟩, hmap⟩

lemma path_degree (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (u : Fin n) : (SimpleGraph.pathGraph n).degree u =
    (if 0 < u.val then 1 else 0) + (if u.val + 1 < n then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_map Fin.valEmbedding]
  have h1 : ((SimpleGraph.pathGraph n).neighborFinset u).map Fin.valEmbedding =
      (range n).filter (fun w => w + 1 = u.val) ∪ (range n).filter (fun w => u.val + 1 = w) := by
    ext w
    simp only [mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
      Fin.valEmbedding_apply, mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩; have := v.2; omega
    · intro hw
      have hwn : w < n := by omega
      exact ⟨⟨w, hwn⟩, by simp only; omega, rfl⟩
  rw [h1, card_union_of_disjoint (by
    rw [disjoint_left]; intro w h1 h2; simp only [mem_filter] at h1 h2; omega)]
  congr 1
  · split_ifs with h
    · rw [card_eq_one]; refine ⟨u.val - 1, ?_⟩
      ext w; simp only [mem_filter, mem_range, mem_singleton]; have := u.2; omega
    · rw [card_eq_zero, filter_eq_empty_iff]; intro w _; omega
  · split_ifs with h
    · rw [card_eq_one]; refine ⟨u.val + 1, ?_⟩
      ext w; simp only [mem_filter, mem_range, mem_singleton]; omega
    · rw [card_eq_zero, filter_eq_empty_iff]; intro w hw; simp only [mem_range] at hw; omega

lemma cyc_adj_aux (n a b : ℕ) (hn : 2 ≤ n) (ha : a < n) (hb : b < n) :
    (n - b + a) % n = 1 ↔ a = b + 1 ∨ (a = 0 ∧ b = n - 1) := by
  rcases Nat.lt_or_ge a b with hab | hab
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : n - b + a = (a - b) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

lemma cycle_adj_val (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ u.val = v.val + 1 ∨ v.val = u.val + 1 ∨
      (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub, cyc_adj_aux n _ _ hn u.2 v.2,
    cyc_adj_aux n _ _ hn v.2 u.2]
  tauto


/-- Subsets of `[0, n)` with no two cyclically consecutive elements. -/
def cycSets (n : ℕ) : Finset (Finset ℕ) :=
  (range n).powerset.filter (fun Y => NoConsec Y ∧ ¬(0 ∈ Y ∧ n - 1 ∈ Y))

lemma cycSets_eq (n : ℕ) (hn : 3 ≤ n) :
    cycSets n = ncSets 0 (n - 1) ∪ (ncSets 1 (n - 3)).image (insert (n - 1)) := by
  ext Y
  simp only [cycSets, ncSets, mem_union, mem_filter, mem_powerset, mem_image]
  constructor
  · rintro ⟨hY, hnc, hcyc⟩
    by_cases ht : n - 1 ∈ Y
    · right
      refine ⟨Y.erase (n - 1), ⟨?_, ?_⟩, insert_erase ht⟩
      · intro x hx
        have hx1 := mem_of_mem_erase hx
        have hne := ne_of_mem_erase hx
        have hxn := mem_range.1 (hY hx1)
        have h0 : x ≠ 0 := by rintro rfl; exact hcyc ⟨hx1, ht⟩
        have h2 : x ≠ n - 2 := by
          rintro rfl; exact hnc _ hx1 (by rwa [show n - 2 + 1 = n - 1 by omega])
        exact mem_Ico.2 ⟨by omega, by omega⟩
      · intro x hx hx'
        exact hnc x (mem_of_mem_erase hx) (mem_of_mem_erase hx')
    · left
      refine ⟨fun x hx => ?_, hnc⟩
      have := mem_range.1 (hY hx)
      have hne : x ≠ n - 1 := by rintro rfl; exact ht hx
      exact mem_Ico.2 ⟨by omega, by omega⟩
  · rintro (⟨hY, hnc⟩ | ⟨Z, ⟨hZ, hnc⟩, rfl⟩)
    · refine ⟨fun x hx => mem_range.2 (by have := mem_Ico.1 (hY hx); omega), hnc, ?_⟩
      rintro ⟨-, h⟩; have := mem_Ico.1 (hY h); omega
    · refine ⟨?_, ?_, ?_⟩
      · intro x hx
        rw [mem_insert] at hx
        rcases hx with rfl | hx
        · exact mem_range.2 (by omega)
        · have := mem_Ico.1 (hZ hx); exact mem_range.2 (by omega)
      · intro x hx hx1
        rw [mem_insert] at hx hx1
        rcases hx with rfl | hx
        · rcases hx1 with h | h
          · omega
          · have := mem_Ico.1 (hZ h); omega
        · rcases hx1 with h | h
          · have := mem_Ico.1 (hZ hx); omega
          · exact hnc x hx h
      · rintro ⟨h0, -⟩
        rw [mem_insert] at h0
        rcases h0 with h | h
        · omega
        · have := mem_Ico.1 (hZ h); omega

lemma card_cycSets (n : ℕ) (hn : 3 ≤ n) :
    (cycSets n).card = Nat.fib (n - 1) + Nat.fib (n + 1) := by
  rw [cycSets_eq n hn, card_union_of_disjoint, card_image_of_injOn, card_ncSets, card_ncSets]
  · rw [show n - 1 + 2 = n + 1 by omega, show n - 3 + 2 = n - 1 by omega, add_comm]
  · intro Y hY Z hZ h
    simp only [coe_filter, mem_powerset, ncSets, Set.mem_ofPred_eq] at hY hZ
    have h1 : n - 1 ∉ Y := fun h' => by have := mem_Ico.1 (hY.1 h'); omega
    have h2 : n - 1 ∉ Z := fun h' => by have := mem_Ico.1 (hZ.1 h'); omega
    rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro Y hY hY2
    obtain ⟨Z, -, rfl⟩ := mem_image.1 hY2
    simp only [ncSets, mem_filter, mem_powerset] at hY
    have := mem_Ico.1 (hY.1 (mem_insert_self _ _)); omega


lemma card_fin_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (univ.filter (fun u : Fin n => p u.val)).card = ((range n).filter p).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u.2, hu⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

lemma path_cond_iff (n : ℕ) [DecidableRel (SimpleGraph.pathGraph n).Adj] (X : Finset (Fin n)) :
    ((∀ v ∈ X, (SimpleGraph.pathGraph n).degree v = 1 + 1) ∧
      (SimpleGraph.pathGraph n).IsIndepSet (X : Set (Fin n))) ↔
    X.map Fin.valEmbedding ∈ ncSets 1 (n - 2) := by
  simp only [ncSets, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_map.1 hx
      have := h1 v hv
      rw [path_degree] at this
      have hv2 : 0 < v.val ∧ v.val + 1 < n := by split_ifs at this with a b <;> omega
      simp only [Fin.valEmbedding_apply]
      exact mem_Ico.2 ⟨by omega, by omega⟩
    · intro x hx hx1
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨w, hw, hw'⟩ := mem_map.1 hx1
      simp only [Fin.valEmbedding_apply] at hw'
      refine h2 (mem_coe.2 hu) (mem_coe.2 hw) (fun h => ?_) ?_
      · rw [h] at hw'; omega
      · rw [SimpleGraph.pathGraph_adj]; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, ?_⟩
    · have := mem_Ico.1 (h1 (mem_map_of_mem _ hv))
      simp only [Fin.valEmbedding_apply] at this
      rw [path_degree]
      split_ifs <;> omega
    · intro u hu w hw _ hadj
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with h | h
      · exact h2 _ (mem_map_of_mem _ (mem_coe.1 hu))
          (mem_map.2 ⟨w, mem_coe.1 hw, by simp [Fin.valEmbedding_apply, h]⟩)
      · exact h2 _ (mem_map_of_mem _ (mem_coe.1 hw))
          (mem_map.2 ⟨u, mem_coe.1 hu, by simp [Fin.valEmbedding_apply, h]⟩)

lemma cycle_cond_iff (n : ℕ) (hn : 3 ≤ n) (X : Finset (Fin n)) :
    (SimpleGraph.cycleGraph n).IsIndepSet (X : Set (Fin n)) ↔
    X.map Fin.valEmbedding ∈ cycSets n := by
  simp only [cycSets, mem_filter, mem_powerset]
  constructor
  · intro h2
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨v, -, rfl⟩ := mem_map.1 hx
      exact mem_range.2 v.2
    · intro x hx hx1
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
      obtain ⟨w, hw, hw'⟩ := mem_map.1 hx1
      simp only [Fin.valEmbedding_apply] at hw'
      refine h2 (mem_coe.2 hu) (mem_coe.2 hw) (fun h => ?_) ?_
      · rw [h] at hw'; omega
      · rw [cycle_adj_val n (by omega)]; omega
    · rintro ⟨h0, h1⟩
      obtain ⟨u, hu, hu'⟩ := mem_map.1 h0
      obtain ⟨w, hw, hw'⟩ := mem_map.1 h1
      simp only [Fin.valEmbedding_apply] at hu' hw'
      refine h2 (mem_coe.2 hu) (mem_coe.2 hw) (fun h => ?_) ?_
      · rw [h] at hu'; omega
      · rw [cycle_adj_val n (by omega)]; omega
  · rintro ⟨-, h1, h2⟩ u hu w hw _ hadj
    rw [cycle_adj_val n (by omega)] at hadj
    have mu : u.val ∈ X.map Fin.valEmbedding := mem_map_of_mem _ (mem_coe.1 hu)
    have mw : w.val ∈ X.map Fin.valEmbedding := mem_map_of_mem _ (mem_coe.1 hw)
    rcases hadj with h | h | ⟨a, b⟩ | ⟨a, b⟩
    · exact h1 _ mw (by rw [← h]; exact mu)
    · exact h1 _ mu (by rw [← h]; exact mw)
    · exact h2 ⟨a ▸ mu, b ▸ mw⟩
    · exact h2 ⟨a ▸ mw, b ▸ mu⟩

open Classical in
theorem counts_main :
    (∀ n, 1 ≤ n → cerNum (corona (SimpleGraph.pathGraph n) (fun _ => 1)) = 2 * n - 1 ∧
      minCertCount (corona (SimpleGraph.pathGraph n) (fun _ => 1)) = Nat.fib n) ∧
    (∀ n, 3 ≤ n → cerNum (corona (SimpleGraph.cycleGraph n) (fun _ => 1)) = 2 * n ∧
      minCertCount (corona (SimpleGraph.cycleGraph n) (fun _ => 1)) =
        Nat.fib (n - 1) + Nat.fib (n + 1)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hr : ∀ v : Fin n, 1 ≤ (fun _ => 1) v := fun _ => le_rfl
    have hdeg : ∀ v, (SimpleGraph.pathGraph n).degree v ≤ (fun _ : Fin n => 1) v + 1 := by
      intro v; rw [path_degree]; split_ifs <;> simp
    obtain ⟨hcer, -⟩ := reduction_main (H := SimpleGraph.pathGraph n) hr
    have hE : (SimpleGraph.pathGraph n).edgeFinset.card = n - 1 := by
      have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.pathGraph n)
      simp only [path_degree, sum_add_distrib, sum_boole, Nat.cast_id] at hs
      rw [card_fin_filter n (fun x => 0 < x), card_fin_filter n (fun x => x + 1 < n)] at hs
      have e1 : (range n).filter (fun x => 0 < x) = Ico 1 n := by
        ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
      have e2 : (range n).filter (fun x => x + 1 < n) = range (n - 1) := by
        ext x; simp only [mem_filter, mem_range]; omega
      rw [e1, e2, Nat.card_Ico, card_range] at hs
      omega
    refine ⟨?_, ?_⟩
    · rw [hcer, fmin_eq (isFMin_empty_iff.2 hdeg), fcost_empty, hE]
      simp only [R, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · rw [minCertCount_eq hr, card_fin_transfer n _ (ncSets 1 (n - 2))]
      · rw [card_ncSets]
        rcases Nat.lt_or_ge n 2 with h | h
        · interval_cases n; rfl
        · rw [show n - 2 + 2 = n by omega]
      · intro Y hY x hx
        simp only [ncSets, mem_filter, mem_powerset] at hY
        have := mem_Ico.1 (hY.1 hx); exact mem_range.2 (by omega)
      · intro X
        exact (isFMin_iff_cond hdeg X).trans (path_cond_iff n X)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hr : ∀ v : Fin (m + 3), 1 ≤ (fun _ => 1) v := fun _ => le_rfl
    have hd2 : ∀ v, (SimpleGraph.cycleGraph (m + 3)).degree v = 2 := fun v =>
      SimpleGraph.cycleGraph_degree_three_le
    have hdeg : ∀ v, (SimpleGraph.cycleGraph (m + 3)).degree v ≤ (fun _ => 1) v + 1 :=
      fun v => by rw [hd2]
    obtain ⟨hcer, -⟩ := reduction_main (H := SimpleGraph.cycleGraph (m + 3)) hr
    have hE : (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by
      have hs := SimpleGraph.sum_degrees_eq_twice_card_edges (SimpleGraph.cycleGraph (m + 3))
      simp only [hd2, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
      omega
    refine ⟨?_, ?_⟩
    · rw [hcer, fmin_eq (isFMin_empty_iff.2 hdeg), fcost_empty, hE]
      simp only [R, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    · rw [minCertCount_eq hr, card_fin_transfer (m + 3) _ (cycSets (m + 3))]
      · exact card_cycSets (m + 3) hn
      · intro Y hY
        simp only [cycSets, mem_filter, mem_powerset] at hY
        exact hY.1
      · intro X
        refine (isFMin_iff_cond hdeg X).trans ?_
        rw [← cycle_cond_iff (m + 3) hn X]
        exact ⟨fun h => h.2, fun h => ⟨fun v _ => by rw [hd2], h⟩⟩

end Fib

end GalazkaWdowicka2026.Lib

open GalazkaWdowicka2026 Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : V → ℕ) (hr : ∀ v, 1 ≤ r v) :
    (IsMinCertDom (corona H r) (Phi H r ∅) ↔ ∀ v, H.degree v ≤ r v + 1) ∧
    ((∀ v, H.degree v ≤ r v + 1) → ∀ D, IsMinCertDom (corona H r) D ↔
      ∃ X : Finset V, (∀ v ∈ X, H.degree v = r v + 1) ∧ H.IsIndepSet (X : Set V) ∧
        D = Phi H r X) ∧
    ((∀ v, H.degree v ≤ r v + 1) →
      ((∀ D, IsMinCertDom (corona H r) D → D = Phi H r ∅) ↔ ∀ v, H.degree v < r v + 1)) := by
  exact GalazkaWdowicka2026.Lib.degree_criterion_main hr
