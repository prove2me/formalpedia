-- Prove2me | solution 1 for ErdosHajnal.bull_narrow
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T02:53:32.476915+00:00
-- url     : https://prove2.me/submissions/9dcbda5d-f983-4d87-abfc-e85ebde5bf90

import Mathlib
import Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph
import Theorems.hex_3c.hex_b9.Thm_StrongPerfectGraph_Main_perfect_iff_berge
open SimpleGraph
open scoped BigOperators Fin.NatCast


open SimpleGraph
open scoped BigOperators

namespace BullReduction

/-- Every induced subgraph is colorable with its clique number. -/
def Perfect {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ s : Set V, (G.induce s).Colorable (G.induce s).cliqueNum

theorem perfect_colorable {V : Type} [Finite V] {G : SimpleGraph V}
    (h : Perfect G) : G.Colorable G.cliqueNum := by
  have hc := (SimpleGraph.colorable_congr (G.induceUnivIso)).mp (h Set.univ)
  exact SimpleGraph.Colorable.mono (G.cliqueNum_induce_le Set.univ) hc

/-- The product bound uses all color classes, bounded by the maximum stable set. -/
theorem card_le_clique_mul_stable {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : G.Colorable G.cliqueNum) :
    Fintype.card V ≤ Gᶜ.cliqueNum * G.cliqueNum := by
  classical
  obtain ⟨C⟩ := h
  have hf : ∀ b ∈ (Finset.univ : Finset (Fin G.cliqueNum)),
      (Finset.univ.filter (fun v : V => C v = b)).card ≤ Gᶜ.cliqueNum := by
    intro b _
    apply SimpleGraph.IsClique.card_le_cliqueNum
    rw [SimpleGraph.isClique_compl]
    intro x hx y hy _
    have hx' : C x = b := (Finset.mem_filter.mp hx).2
    have hy' : C y = b := (Finset.mem_filter.mp hy).2
    exact fun hadj => C.valid hadj (hx'.trans hy'.symm)
  simpa using Finset.card_le_mul_card_image_of_maps_to
    (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset (Fin G.cliqueNum)))
    (f := fun v => C v) (fun _ _ => Finset.mem_univ _) Gᶜ.cliqueNum hf

theorem perfect_square_bound {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Perfect G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      Fintype.card V ≤ s.card ^ 2 := by
  have hp := card_le_clique_mul_stable G (perfect_colorable h)
  by_cases hc : Gᶜ.cliqueNum ≤ G.cliqueNum
  · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    refine ⟨s, Or.inl hs.isClique, ?_⟩
    rw [hs.card_eq, pow_two]
    exact hp.trans (Nat.mul_le_mul_right _ hc)
  · obtain ⟨s, hs⟩ := Gᶜ.exists_isNClique_cliqueNum
    refine ⟨s, Or.inr hs.isClique, ?_⟩
    rw [hs.card_eq, pow_two]
    exact hp.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge hc))

theorem perfect_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Perfect G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨s, hs, hsq⟩ := perfect_square_bound G h
  refine ⟨s, hs, ?_⟩
  have hsq' : (Fintype.card V : ℝ) ≤ (s.card : ℝ) ^ 2 := by exact_mod_cast hsq
  rw [← Real.sqrt_eq_rpow]
  calc
    Real.sqrt (Fintype.card V : ℝ) ≤ Real.sqrt ((s.card : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hsq'
    _ = (s.card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-- Paper's narrowness, using finsets to enumerate all induced perfect graphs. -/
def Narrow {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
    (∀ s : Finset V, Perfect (G.induce (s : Set V)) → ∑ v ∈ s, w v ≤ 1) →
    ∑ v : V, (w v)^2 ≤ 1

theorem perfect_empty {V : Type} (G : SimpleGraph V) :
    Perfect (G.induce (↑(∅ : Finset V) : Set V)) := by
  intro s
  have : IsEmpty (↑(∅ : Finset V) : Set V) :=
    ⟨fun v => by simpa using v.property⟩
  have : IsEmpty s := ⟨fun v => isEmptyElim v.val⟩
  exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

theorem exists_max_perfect {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ s : Finset V, Perfect (G.induce (s : Set V)) ∧
      ∀ t : Finset V, Perfect (G.induce (t : Set V)) → t.card ≤ s.card := by
  classical
  let P : Finset (Finset V) := Finset.univ.filter (fun s => Perfect (G.induce (s : Set V)))
  have hp : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, perfect_empty G⟩⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image P Finset.card hp
  exact ⟨s, (Finset.mem_filter.mp hs).2,
    fun t ht => hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

theorem narrow_large_perfect {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Narrow G) :
    ∃ s : Finset V, Perfect (G.induce (s : Set V)) ∧
      Fintype.card V ≤ s.card ^ 2 := by
  classical
  obtain ⟨s, hs, hm⟩ := exists_max_perfect G
  refine ⟨s, hs, ?_⟩
  by_cases hz : s.card = 0
  · have hw := h (fun _ => 2) (fun _ => by norm_num) (by
      intro t ht
      have ht0 : t.card = 0 := by have := hm t ht; omega
      simp [Finset.card_eq_zero.mp ht0])
    have hn : (Fintype.card V : ℝ) * 4 ≤ 1 := by norm_num at hw ⊢; simpa using hw
    have hzero : Fintype.card V = 0 := by
      by_contra hnz
      have hpos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hnz)
      linarith
    simp [hz, hzero]
  · have hp : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hw := h (fun _ => 1 / (s.card : ℝ)) (fun _ => by positivity) (by
      intro t ht
      have hb : (t.card : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hm t ht
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_one_div, div_le_one hp]
      exact hb)
    have hw' : (Fintype.card V : ℝ) / (s.card : ℝ)^2 ≤ 1 := by
      simpa [div_pow, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using hw
    have hn := (div_le_one (sq_pos_of_pos hp)).mp hw'
    exact_mod_cast hn

/-- The complement of an induced simple graph is the induced complement. -/
theorem compl_induce_eq {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext a b
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

theorem lift_clique {V : Type} (G : SimpleGraph V) (s : Finset V)
    (t : Finset (↑s : Set V)) (ht : (G.induce (↑s : Set V)).IsClique t) :
    G.IsClique (t.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [SimpleGraph.isClique_induce_iff] at ht
  simpa only [Finset.coe_map, Function.Embedding.coeFn_mk] using ht

theorem narrow_quarter {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Narrow G) :
    ∃ s : Finset V, (G.IsClique s ∨ Gᶜ.IsClique s) ∧
      (s.card : ℝ) ≥ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) := by
  classical
  obtain ⟨p, hp, hn⟩ := narrow_large_perfect G h
  obtain ⟨t, ht, hsize⟩ := perfect_half (G.induce (↑p : Set V)) hp
  let s : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨s, ?_, ?_⟩
  · rcases ht with ht | ht
    · exact Or.inl (lift_clique G p t ht)
    · rw [compl_induce_eq] at ht
      exact Or.inr (lift_clique Gᶜ p t ht)
  · have hn' : (Fintype.card V : ℝ) ≤ (p.card : ℝ)^2 := by exact_mod_cast hn
    have hsqrt : Real.sqrt (Fintype.card V : ℝ) ≤ (p.card : ℝ) := by
      calc
        _ ≤ Real.sqrt ((p.card : ℝ)^2) := Real.sqrt_le_sqrt hn'
        _ = _ := Real.sqrt_sq (Nat.cast_nonneg _)
    rw [← show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num,
      Real.rpow_mul (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp only [s, Finset.card_map]
    have hcard : Fintype.card (↑p : Set V) = p.card := by simp
    rw [hcard, ← Real.sqrt_eq_rpow] at hsize
    exact (Real.sqrt_le_sqrt hsqrt).trans hsize

#print axioms perfect_half
#print axioms narrow_large_perfect
#print axioms narrow_quarter

/-- Subsingletons are perfect, including empty induced subgraphs. -/
theorem perfect_subsingleton {V : Type} [Subsingleton V] (G : SimpleGraph V) :
    Perfect G := by
  intro s
  by_cases hn : Nonempty s
  · obtain ⟨v⟩ := hn
    have hcl : 1 ≤ (G.induce s).cliqueNum := by
      have hc : (G.induce s).IsClique (↑({v} : Finset s) : Set s) := by simp
      simpa using (SimpleGraph.IsClique.card_le_cliqueNum (tc := hc))
    have hc : (G.induce s).Colorable 1 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
      intro a b hab
      exact False.elim ((G.induce s).ne_of_adj hab (Subsingleton.elim a b))
    exact SimpleGraph.Colorable.mono hcl hc
  · have : IsEmpty s := ⟨fun v => hn ⟨v⟩⟩
    exact ⟨SimpleGraph.Coloring.ofIsEmpty⟩

theorem perfect_singleton {V : Type} (G : SimpleGraph V) (v : V) :
    Perfect (G.induce (↑({v} : Finset V) : Set V)) := by
  have : Subsingleton (↑({v} : Finset V) : Set V) := by
    constructor
    intro a b
    apply Subtype.ext
    have ha : a.val = v := by simpa using a.property
    have hb : b.val = v := by simpa using b.property
    exact ha.trans hb.symm
  exact perfect_subsingleton _

/-- Homogeneity can equivalently be expressed by equal external adjacency. -/
def Homogeneous {V : Type} (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ a ∉ X, (∀ x ∈ X, G.Adj a x) ∨ (∀ x ∈ X, ¬ G.Adj a x)

theorem homogeneous_external_adj {V : Type} {G : SimpleGraph V} {X : Set V}
    (h : Homogeneous G X) {a x y : V} (ha : a ∉ X) (hx : x ∈ X) (hy : y ∈ X) :
    G.Adj a x ↔ G.Adj a y := by
  rcases h a ha with hc | hc
  · exact iff_of_true (hc x hx) (hc y hy)
  · exact iff_of_false (hc x hx) (hc y hy)

/-- Substitute F for the distinguished vertex none of Q. -/
def substitute {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B) :
    SimpleGraph (A ⊕ B) where
  Adj x y := match x, y with
    | .inl a, .inl b => Q.Adj (some a) (some b)
    | .inl a, .inr _ => Q.Adj (some a) none
    | .inr _, .inl b => Q.Adj none (some b)
    | .inr a, .inr b => F.Adj a b
  symm := by constructor; intro x y h; cases x <;> cases y <;> exact SimpleGraph.Adj.symm h
  loopless := by constructor; intro x; cases x <;> exact SimpleGraph.irrefl _

/-- With a representative b, the quotient really is an induced subgraph of
the substituted graph, so induced forbidden configurations pull back. -/
def quotientEmbedding {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    (b : B) : Q ↪g substitute Q F where
  toFun x := x.elim (.inr b) Sum.inl
  inj' := by intro x y h; cases x <;> cases y <;> simp_all
  map_rel_iff' := by
    intro x y
    change (substitute Q F).Adj (x.elim (.inr b) Sum.inl) (y.elim (.inr b) Sum.inl) ↔ Q.Adj x y
    cases x <;> cases y <;> simp [substitute]

/-- The substituted block is also an induced subgraph. -/
def blockEmbedding {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B) :
    F ↪g substitute Q F where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := by intro x y; rfl

/-- Scaling narrowness by a nonnegative cap on perfect-subgraph weights.
The zero-cap case uses the perfect singleton lemma rather than dividing by zero. -/
theorem narrow_weight_cap {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Narrow G) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (K : ℝ) (hK : 0 ≤ K)
    (hcap : ∀ s : Finset V, Perfect (G.induce (s : Set V)) → ∑ v ∈ s, w v ≤ K) :
    ∑ v : V, (w v)^2 ≤ K^2 := by
  classical
  rcases eq_or_lt_of_le hK with hz | hp
  · have hwz : ∀ v, w v = 0 := by
      intro v
      have hv := hcap {v} (perfect_singleton G v)
      simp [← hz] at hv
      exact le_antisymm hv (hw v)
    simp [hwz, ← hz]
  · have hscaled := h (fun v => w v / K) (fun v => div_nonneg (hw v) hK) (by
      intro s hs
      rw [← Finset.sum_div]
      exact (div_le_one hp).mpr (hcap s hs))
    have hscaled' : (∑ v : V, (w v)^2) / K^2 ≤ 1 := by
      simpa [div_pow, Finset.sum_div] using hscaled
    exact (div_le_one (sq_pos_of_pos hp)).mp hscaled'

theorem exists_max_perfect_weight {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ s : Finset V, Perfect (G.induce (s : Set V)) ∧
      ∀ t : Finset V, Perfect (G.induce (t : Set V)) →
        (∑ v ∈ t, w v) ≤ ∑ v ∈ s, w v := by
  classical
  let P : Finset (Finset V) := Finset.univ.filter (fun s => Perfect (G.induce (s : Set V)))
  have hp : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, perfect_empty G⟩⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image P (fun t => ∑ v ∈ t, w v) hp
  exact ⟨s, (Finset.mem_filter.mp hs).2,
    fun t ht => hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

noncomputable def graft {A B : Type} (p : Finset (Option A)) (t : Finset B) :
    Finset (A ⊕ B) := by
  classical
  exact p.eraseNone.map Function.Embedding.inl ∪
    if none ∈ p then t.map Function.Embedding.inr else ∅

theorem sum_graft {A B : Type} (p : Finset (Option A)) (t : Finset B) (w : A ⊕ B → ℝ) :
    (∑ v ∈ graft p t, w v) =
      ∑ v ∈ p, v.elim (∑ b ∈ t, w (.inr b)) (fun a => w (.inl a)) := by
  classical
  let f : Option A → ℝ := fun v => v.elim (∑ b ∈ t, w (.inr b)) (fun a => w (.inl a))
  have hsum : (∑ a ∈ p.eraseNone, w (.inl a)) = ∑ v ∈ p.erase none, f v := by
    rw [← Finset.map_some_eraseNone, Finset.sum_map]
    rfl
  change (∑ v ∈ graft p t, w v) = ∑ v ∈ p, f v
  by_cases hn : none ∈ p
  · rw [graft, if_pos hn, Finset.sum_union (by
      simp only [Finset.disjoint_left, Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply]
      rintro x ⟨a, _, rfl⟩ ⟨b, _, hab⟩
      cases hab)]
    simp only [Finset.sum_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    rw [hsum, ← Finset.sum_erase_add p f hn]
    rfl
  · rw [graft, if_neg hn, Finset.union_empty, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    rw [hsum, Finset.erase_eq_of_notMem hn]

/-- The analytic half of Section 5, conditional on the precise perfect-graft
property. No graph structural result is assumed implicitly. -/
theorem narrow_substitute_of_perfect_graft {A B : Type} [Fintype A] [Fintype B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    (hQ : Narrow Q) (hF : Narrow F)
    (hpatch : ∀ (p : Finset (Option A)) (t : Finset B),
      Perfect (Q.induce (p : Set (Option A))) → Perfect (F.induce (t : Set B)) →
      Perfect ((substitute Q F).induce (graft p t : Set (A ⊕ B)))) :
    Narrow (substitute Q F) := by
  classical
  intro w hw hcap
  obtain ⟨t, ht, hm⟩ := exists_max_perfect_weight F (fun b => w (.inr b))
  let K : ℝ := ∑ b ∈ t, w (.inr b)
  have hK : 0 ≤ K := Finset.sum_nonneg (fun b _ => hw (.inr b))
  have hblock := narrow_weight_cap F hF (fun b => w (.inr b)) (fun b => hw (.inr b)) K hK hm
  let wQ : Option A → ℝ := fun v => v.elim K (fun a => w (.inl a))
  have hquot := hQ wQ (by
    intro v
    cases v with
    | none => exact hK
    | some a => exact hw (.inl a)) (by
    intro p hp
    have hc := hcap (graft p t) (hpatch p t hp ht)
    rwa [sum_graft] at hc)
  have hquot' : K^2 + ∑ a : A, (w (.inl a))^2 ≤ 1 := by
    simpa [wQ, Fintype.sum_option] using hquot
  rw [Fintype.sum_sum_type]
  linarith

#print axioms perfect_subsingleton
#print axioms homogeneous_external_adj
#print axioms quotientEmbedding
#print axioms blockEmbedding
#print axioms narrow_weight_cap
#print axioms narrow_substitute_of_perfect_graft

end BullReduction

namespace BullReduction

lemma clique_map_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) {K : Finset V} (hK : G.IsClique K) :
    H.IsClique (K.map e.toEmbedding : Finset W) := by
  rw [Finset.coe_map]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  exact e.map_adj_iff.mpr (hK hx hy (ne_of_apply_ne _ hxy))

lemma cliqueNum_le_embedding {V W : Type} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) : G.cliqueNum ≤ H.cliqueNum := by
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have h := (clique_map_embedding e hK.isClique).card_le_cliqueNum
  simpa [hK.card_eq] using h

lemma cliqueNum_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.cliqueNum = H.cliqueNum :=
  le_antisymm (cliqueNum_le_embedding e.toEmbedding) (cliqueNum_le_embedding e.symm.toEmbedding)

lemma perfect_of_embedding {V W : Type} [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ↪g H) (hH : Perfect H) : Perfect G := by
  letI : Finite V := Finite.of_injective e e.injective
  intro s
  let e' : G.induce s ↪g H := e.comp (SimpleGraph.Embedding.induce (G := G) s)
  let i := e'.isoInduceRange
  rw [cliqueNum_iso i]
  exact (SimpleGraph.colorable_congr i).mpr (hH (Set.range e'))

lemma perfect_induce {V : Type} [Finite V] {G : SimpleGraph V} (hG : Perfect G) (s : Set V) :
    Perfect (G.induce s) := perfect_of_embedding (SimpleGraph.Embedding.induce (G := G) s) hG

lemma perfect_iso {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Perfect G ↔ Perfect H :=
  ⟨perfect_of_embedding e.symm.toEmbedding, perfect_of_embedding e.toEmbedding⟩

lemma colorable_add_stable {V : Type} (G : SimpleGraph V) (S : Set V) (n : ℕ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (hC : (G.induce Sᶜ).Colorable n) : G.Colorable (n+1) := by
  classical
  obtain ⟨C⟩ := hC
  let f : V → Option (Fin n) := fun x => if hx : x ∈ S then none else some (C ⟨x,hx⟩)
  have col : G.Coloring (Option (Fin n)) := SimpleGraph.Coloring.mk f (by
    intro x y hxy
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · exact False.elim (hS x hx y hy hxy)
    · simp [f,hx,hy]
    · simp [f,hx,hy]
    · simpa [f,hx,hy] using C.valid (show (G.induce Sᶜ).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy))
  simpa [Nat.add_comm] using col.colorable

lemma cliqueNum_lt_of_hits {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V)
    (hS : ∀ K : Finset V, G.IsNClique G.cliqueNum K → ∃ x ∈ K, x ∈ S) :
    (G.induce Sᶜ).cliqueNum < G.cliqueNum := by
  classical
  have hle := G.cliqueNum_induce_le Sᶜ
  by_contra! hge
  have heq := le_antisymm hle hge
  obtain ⟨K,hK⟩ := (G.induce Sᶜ).exists_isNClique_cliqueNum
  let e := SimpleGraph.Embedding.induce (G := G) Sᶜ
  have hK' : G.IsNClique G.cliqueNum (K.map e.toEmbedding) :=
    ⟨clique_map_embedding e hK.isClique, by rw [Finset.card_map, hK.card_eq, heq]⟩
  obtain ⟨x,hx,hxs⟩ := hS _ hK'
  obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx
  exact y.property hxs

#print axioms perfect_iso
#print axioms perfect_induce
#print axioms colorable_add_stable
#print axioms cliqueNum_lt_of_hits

end BullReduction

namespace BullReduction

/-- Join: retain each graph and put all possible edges between them. -/
def graphJoin {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A ⊕ B) := (Gᶜ ⊕g Hᶜ)ᶜ

lemma perfect_sum {A B : Type} [Finite A] [Finite B] {G : SimpleGraph A} {H : SimpleGraph B}
    (hG : Perfect G) (hH : Perfect H) : Perfect (G ⊕g H) := by
  classical
  intro s
  let a : Set A := {x | Sum.inl x ∈ s}
  let b : Set B := {x | Sum.inr x ∈ s}
  let J := (G ⊕g H).induce s
  let eL : G.induce a ↪g J := {
    toFun := fun x => ⟨Sum.inl x.val,x.property⟩
    inj' := by intro x y he; apply Subtype.ext; simpa using congrArg Subtype.val he
    map_rel_iff' := by intro x y; rfl }
  let eR : H.induce b ↪g J := {
    toFun := fun x => ⟨Sum.inr x.val,x.property⟩
    inj' := by intro x y he; apply Subtype.ext; simpa using congrArg Subtype.val he
    map_rel_iff' := by intro x y; rfl }
  let f : J →g (G.induce a ⊕g H.induce b) := {
    toFun := fun x => match x with
      | ⟨Sum.inl v,hv⟩ => Sum.inl ⟨v,hv⟩
      | ⟨Sum.inr v,hv⟩ => Sum.inr ⟨v,hv⟩
    map_rel' := by rintro ⟨x,hx⟩ ⟨y,hy⟩; cases x <;> cases y <;> exact id }
  apply SimpleGraph.Colorable.of_hom f
  apply SimpleGraph.Colorable.mono (max_le (cliqueNum_le_embedding eL) (cliqueNum_le_embedding eR))
  exact (hG a).sum_max (hH b)

set_option maxHeartbeats 1500000 in
lemma perfect_join {A B : Type} [Finite A] [Finite B] {G : SimpleGraph A} {H : SimpleGraph B}
    (hG : Perfect G) (hH : Perfect H) : Perfect (graphJoin G H) := by
  classical
  intro s
  let a : Set A := {x | Sum.inl x ∈ s}
  let b : Set B := {x | Sum.inr x ∈ s}
  let J := (graphJoin G H).induce s
  let eL : G.induce a ↪g J := {
    toFun := fun x => ⟨Sum.inl x.val,x.property⟩
    inj' := by intro x y he; apply Subtype.ext; simpa using congrArg Subtype.val he
    map_rel_iff' := by
      intro x y
      change (graphJoin G H).Adj (Sum.inl x.val) (Sum.inl y.val) ↔ G.Adj x.val y.val
      simp only [graphJoin, SimpleGraph.compl_adj, SimpleGraph.sum_adj_inl]
      constructor
      · rintro ⟨hne, hnadj⟩
        by_contra hn
        exact hnadj ⟨fun he => hne (congrArg Sum.inl he), hn⟩
      · intro ha
        exact ⟨fun he => G.ne_of_adj ha (Sum.inl.inj he), fun h => h.2 ha⟩ }
  let eR : H.induce b ↪g J := {
    toFun := fun x => ⟨Sum.inr x.val,x.property⟩
    inj' := by intro x y he; apply Subtype.ext; simpa using congrArg Subtype.val he
    map_rel_iff' := by
      intro x y
      change (graphJoin G H).Adj (Sum.inr x.val) (Sum.inr y.val) ↔ H.Adj x.val y.val
      simp only [graphJoin, SimpleGraph.compl_adj, SimpleGraph.sum_adj_inr]
      constructor
      · rintro ⟨hne, hnadj⟩
        by_contra hn
        exact hnadj ⟨fun he => hne (congrArg Sum.inr he), hn⟩
      · intro ha
        exact ⟨fun he => H.ne_of_adj ha (Sum.inr.inj he), fun h => h.2 ha⟩ }
  have hcross (x : a) (y : b) : J.Adj (eL x) (eR y) := by
    change (graphJoin G H).Adj (Sum.inl x.val) (Sum.inr y.val)
    simp [graphJoin, SimpleGraph.compl_adj]
  obtain ⟨K,hK⟩ := (G.induce a).exists_isNClique_cliqueNum
  obtain ⟨L,hL⟩ := (H.induce b).exists_isNClique_cliqueNum
  have hd : Disjoint (K.map eL.toEmbedding) (L.map eR.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,_,he⟩ := Finset.mem_map.mp hy
    have he' : Sum.inr v.val = Sum.inl u.val := congrArg Subtype.val he
    cases he'
  have hcl : J.IsClique ((K.map eL.toEmbedding ∪ L.map eR.toEmbedding : Finset s) : Set s) := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact clique_map_embedding eL hK.isClique hx hy hxy
    · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
      exact hcross u v
    · obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hy
      exact (hcross v u).symm
    · exact clique_map_embedding eR hL.isClique hx hy hxy
  have hbound := hcl.card_le_cliqueNum
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_map, hK.card_eq, hL.card_eq] at hbound
  obtain ⟨CL⟩ := hG a
  obtain ⟨CR⟩ := hH b
  let c : s → Fin (G.induce a).cliqueNum ⊕ Fin (H.induce b).cliqueNum := fun x => match x with
    | ⟨Sum.inl v,hv⟩ => Sum.inl (CL ⟨v,hv⟩)
    | ⟨Sum.inr v,hv⟩ => Sum.inr (CR ⟨v,hv⟩)
  have hc : J.Coloring (Fin (G.induce a).cliqueNum ⊕ Fin (H.induce b).cliqueNum) :=
    SimpleGraph.Coloring.mk c (by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ hadj
      cases x with
      | inl x => cases y with
        | inl y =>
          have h : (G.induce a).Adj ⟨x,hx⟩ ⟨y,hy⟩ := eL.map_adj_iff.mp hadj
          simpa [c] using CL.valid h
        | inr y => simp [c]
      | inr x => cases y with
        | inl y => simp [c]
        | inr y =>
          have h : (H.induce b).Adj ⟨x,hx⟩ ⟨y,hy⟩ := eR.map_adj_iff.mp hadj
          simpa [c] using CR.valid h)
  apply SimpleGraph.Colorable.mono hbound
  simpa using hc.colorable

#print axioms perfect_sum
#print axioms perfect_join

end BullReduction

namespace BullReduction

/-- Collapse all block vertices to the distinguished quotient vertex. -/
def collapse {A B : Type} : A ⊕ B → Option A := Sum.elim some (fun _ => none)

def qset {A B : Type} (s : Set (A ⊕ B)) : Set (Option A) := Set.range (fun x : s => collapse x.val)

def qvertex {A B : Type} {s : Set (A ⊕ B)} (x : s) : qset s := ⟨collapse x.val,⟨x,rfl⟩⟩

lemma qvertex_surj {A B : Type} {s : Set (A ⊕ B)} : Function.Surjective (@qvertex A B s) := by
  rintro ⟨v,x,hx⟩
  exact ⟨x,Subtype.ext hx⟩

lemma qset_mono {A B : Type} {s t : Set (A ⊕ B)} (h : s ⊆ t) : qset s ⊆ qset t := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x.val,h x.property⟩,rfl⟩

lemma adj_of_quotient_adj {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    {x y : A ⊕ B} (h : Q.Adj (collapse x) (collapse y)) : (substitute Q F).Adj x y := by
  cases x <;> cases y <;> simpa [collapse,substitute] using h

lemma adj_iff_quotient_adj {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    {x y : A ⊕ B} (h : collapse x ≠ collapse y) :
    (substitute Q F).Adj x y ↔ Q.Adj (collapse x) (collapse y) := by
  cases x <;> cases y <;> simp [collapse,substitute] at h ⊢

noncomputable def qrepresentative {A B : Type} {s : Set (A ⊕ B)} : qset s → s :=
  Function.surjInv qvertex_surj

lemma qrepresentative_right {A B : Type} {s : Set (A ⊕ B)} (v : qset s) :
    qvertex (qrepresentative v) = v := Function.rightInverse_surjInv qvertex_surj v

/-- The quotient restricted to the vertices actually present embeds in the
substitution by picking one representative for the nonempty block, if any. -/
noncomputable def qembedding {A B : Type} (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    (s : Set (A ⊕ B)) : Q.induce (qset s) ↪g (substitute Q F).induce s where
  toFun := qrepresentative
  inj' := by intro x y he; simpa only [qrepresentative_right] using congrArg qvertex he
  map_rel_iff' := by
    intro x y
    by_cases h : x = y
    · subst y; simp
    · have hne : collapse (qrepresentative x).val ≠ collapse (qrepresentative y).val := by
        intro he
        apply h
        have he' : qvertex (qrepresentative x) = qvertex (qrepresentative y) := Subtype.ext he
        simpa only [qrepresentative_right] using he'
      change (substitute Q F).Adj (qrepresentative x).val (qrepresentative y).val ↔ Q.Adj x.val y.val
      rw [adj_iff_quotient_adj Q F hne]
      have hx := congrArg Subtype.val (qrepresentative_right x)
      have hy := congrArg Subtype.val (qrepresentative_right y)
      exact hx ▸ hy ▸ Iff.rfl

lemma colorable_no_block {A B : Type} [Finite A] [Finite B] (Q : SimpleGraph (Option A))
    (F : SimpleGraph B) (s : Set (A ⊕ B)) (hQ : Perfect (Q.induce (qset s)))
    (hn : ∀ b : B, Sum.inr b ∉ s) :
    ((substitute Q F).induce s).Colorable ((substitute Q F).induce s).cliqueNum := by
  let f : (substitute Q F).induce s →g Q.induce (qset s) := {
    toFun := qvertex
    map_rel' := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ hadj
      cases x with
      | inl a => cases y with
        | inl b => exact hadj
        | inr b => exact False.elim (hn b hy)
      | inr a => exact False.elim (hn a hx) }
  exact SimpleGraph.Colorable.of_hom f ((perfect_colorable hQ).mono (cliqueNum_le_embedding (qembedding Q F s)))

#print axioms qembedding
#print axioms colorable_no_block

end BullReduction

namespace BullReduction

lemma collapse_inj_of_not_none {A B : Type} {x y : A ⊕ B}
    (he : collapse x = collapse y) (hn : collapse x ≠ none) : x = y := by
  cases x <;> cases y <;> simp_all [collapse]

set_option maxHeartbeats 1500000 in
/-- The Lovász replication argument for an entire nonempty clique of copies.
A quotient color class, using just one of the copies, meets every maximum
clique of the expanded graph. -/
lemma expansion_stable_hits {A B : Type} [Finite A] [Finite B]
    (Q : SimpleGraph (Option A)) (s : Set (A ⊕ B))
    (hQ : Perfect (Q.induce (qset s))) (b : B) (hb : Sum.inr b ∈ s) :
    ∃ S : Set s,
      (∀ x ∈ S, ∀ y ∈ S, ¬ ((substitute Q (⊤ : SimpleGraph B)).induce s).Adj x y) ∧
      (∀ K : Finset s, ((substitute Q (⊤ : SimpleGraph B)).induce s).IsNClique
        ((substitute Q (⊤ : SimpleGraph B)).induce s).cliqueNum K → ∃ x ∈ K, x ∈ S) := by
  classical
  let J := (substitute Q (⊤ : SimpleGraph B)).induce s
  let x0 : s := ⟨Sum.inr b,hb⟩
  obtain ⟨C⟩ := perfect_colorable hQ
  let f : s → Fin (Q.induce (qset s)).cliqueNum := fun x => C (qvertex x)
  let S : Set s := {x | f x = f x0 ∧ (collapse x.val ≠ none ∨ x = x0)}
  refine ⟨S, ?_, ?_⟩
  · intro x hx y hy hadj
    have hx' : f x = f x0 ∧ (collapse x.val ≠ none ∨ x = x0) := hx
    have hy' : f y = f x0 ∧ (collapse y.val ≠ none ∨ y = x0) := hy
    by_cases he : collapse x.val = collapse y.val
    · by_cases hn : collapse x.val = none
      · have hx0 := hx'.2.resolve_left (not_not_intro hn)
        have hy0 := hy'.2.resolve_left (not_not_intro (he.symm.trans hn))
        exact J.ne_of_adj hadj (hx0.trans hy0.symm)
      · exact J.ne_of_adj hadj (Subtype.ext (collapse_inj_of_not_none he hn))
    · have hadj' : (Q.induce (qset s)).Adj (qvertex x) (qvertex y) :=
        (adj_iff_quotient_adj Q (⊤ : SimpleGraph B) he).mp hadj
      exact C.valid hadj' (hx'.1.trans hy'.1.symm)
  · intro K hK
    by_contra! havoid
    have h0not : x0 ∉ K := fun hx => havoid x0 hx ⟨rfl,Or.inr rfl⟩
    have hnoBlock : ∀ x ∈ K, collapse x.val ≠ none := by
      intro x hx hxn
      have hins : J.IsClique (↑(insert x0 K) : Set s) := by
        rw [Finset.coe_insert]
        apply hK.isClique.insert
        intro y hy hne
        by_cases hyn : collapse y.val = none
        · rcases y with ⟨y,hy'⟩
          cases y with
          | inl a => simp [collapse] at hyn
          | inr b' =>
            change (⊤ : SimpleGraph B).Adj b b'
            exact fun h => hne (Subtype.ext (congrArg Sum.inr h))
        · have hd : collapse x.val ≠ collapse y.val := by rw [hxn]; exact Ne.symm hyn
          have hxy : x ≠ y := fun he => hd (congrArg (fun z : s => collapse z.val) he)
          have hq := (adj_iff_quotient_adj Q (⊤ : SimpleGraph B) hd).mp (hK.isClique hx hy hxy)
          apply adj_of_quotient_adj Q (⊤ : SimpleGraph B)
          change Q.Adj none (collapse y.val)
          rw [hxn] at hq
          exact hq
      have hbound := hins.card_le_cliqueNum
      rw [Finset.card_insert_of_notMem h0not, hK.card_eq] at hbound
      exact (Nat.not_succ_le_self _ hbound)
    have hmaps : Set.MapsTo f (K : Set s) (↑(Finset.univ.erase (f x0)) : Set (Fin (Q.induce (qset s)).cliqueNum)) := by
      intro x hx
      apply Finset.mem_erase.mpr
      exact ⟨fun he => havoid x hx ⟨he,Or.inl (hnoBlock x hx)⟩, Finset.mem_univ _⟩
    have hinj : (K : Set s).InjOn f := by
      intro x hx y hy he
      by_contra hne
      have hxy := hK.isClique hx hy hne
      have hd : collapse x.val ≠ collapse y.val := fun h => hne (Subtype.ext (collapse_inj_of_not_none h (hnoBlock x hx)))
      have hadj : (Q.induce (qset s)).Adj (qvertex x) (qvertex y) :=
        (adj_iff_quotient_adj Q (⊤ : SimpleGraph B) hd).mp hxy
      exact C.valid hadj he
    have hbound := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,hK.card_eq] at hbound
    have hpos : 0 < (Q.induce (qset s)).cliqueNum := Nat.zero_lt_of_lt (f x0).isLt
    have hle := cliqueNum_le_embedding (qembedding Q (⊤ : SimpleGraph B) s)
    omega

set_option maxHeartbeats 2000000 in
/-- All induced subsets of a clique expansion are optimally colorable whenever
its actual quotient restriction is perfect. Covers zero copies too. -/
lemma expansion_colorable {A B : Type} [Finite A] [Finite B]
    (Q : SimpleGraph (Option A)) (s : Set (A ⊕ B)) (hQ : Perfect (Q.induce (qset s))) :
    ((substitute Q (⊤ : SimpleGraph B)).induce s).Colorable
      ((substitute Q (⊤ : SimpleGraph B)).induce s).cliqueNum := by
  classical
  let J := substitute Q (⊤ : SimpleGraph B)
  have aux : ∀ n : ℕ, ∀ t : Set (A ⊕ B), (J.induce t).cliqueNum = n →
      Perfect (Q.induce (qset t)) → (J.induce t).Colorable n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht hP
      by_cases hB : ∃ b : B, Sum.inr b ∈ t
      · obtain ⟨b,hb⟩ := hB
        obtain ⟨S,hS,hHits⟩ := expansion_stable_hits Q t hP b hb
        let e : (J.induce t).induce Sᶜ ↪g J :=
          (SimpleGraph.Embedding.induce (G := J) t).comp (SimpleGraph.Embedding.induce (G := J.induce t) Sᶜ)
        let t' : Set (A ⊕ B) := Set.range e
        let i := e.isoInduceRange
        have hsub : t' ⊆ t := by rintro _ ⟨x,rfl⟩; exact x.val.property
        have hP' : Perfect (Q.induce (qset t')) :=
          perfect_of_embedding (Q.induceHomOfLE (qset_mono hsub)) hP
        have hlt : (J.induce t').cliqueNum < n := by
          rw [← cliqueNum_iso i, ← ht]
          exact cliqueNum_lt_of_hits (J.induce t) S hHits
        have hc := ih (J.induce t').cliqueNum hlt t' rfl hP'
        have hrest := (colorable_congr i).mpr hc
        have hplus := colorable_add_stable (J.induce t) S _ hS hrest
        exact hplus.mono (by omega)
      · rw [← ht]
        exact colorable_no_block Q (⊤ : SimpleGraph B) t hP (by simpa only [not_exists] using hB)
  exact aux _ s rfl hQ

lemma perfect_expansion {A B : Type} [Finite A] [Finite B] (Q : SimpleGraph (Option A))
    (hQ : Perfect Q) : Perfect (substitute Q (⊤ : SimpleGraph B)) := by
  intro s
  exact expansion_colorable Q s (perfect_induce hQ (qset s))

#print axioms expansion_stable_hits
#print axioms expansion_colorable
#print axioms perfect_expansion

end BullReduction

namespace BullReduction

/-- The selected block vertices. -/
def blockSet {A B : Type} (s : Set (A ⊕ B)) : Set B := {b | Sum.inr b ∈ s}

/-- Retain the selected outside vertices and replace the block with a full clique. -/
def expandedSet {A B : Type} (s : Set (A ⊕ B)) (m : ℕ) : Set (A ⊕ Fin m) :=
  {x | match x with | .inl a => Sum.inl a ∈ s | .inr _ => True}

set_option maxHeartbeats 3000000 in
/-- The clique expansion at the block clique number both embeds into the
original restricted graph and receives a homomorphism from it. A maximum
block clique supplies the embedding; an optimal block coloring supplies the
homomorphism. The clique numbers therefore coincide, and the original graph
inherits the expansion's optimal coloring. -/
lemma substitution_palette {A B : Type} [Finite A] [Finite B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B) (s : Set (A ⊕ B))
    (hQ : Perfect (Q.induce (qset s))) (hF : Perfect (F.induce (blockSet s))) :
    let J := (substitute Q F).induce s
    let m := (F.induce (blockSet s)).cliqueNum
    let E := (substitute Q (⊤ : SimpleGraph (Fin m))).induce (expandedSet s m)
    J.cliqueNum = E.cliqueNum ∧ J.Colorable J.cliqueNum := by
  classical
  let J := (substitute Q F).induce s
  let m := (F.induce (blockSet s)).cliqueNum
  let t := expandedSet s m
  let E := (substitute Q (⊤ : SimpleGraph (Fin m))).induce t
  change J.cliqueNum = E.cliqueNum ∧ J.Colorable J.cliqueNum
  obtain ⟨K,hK⟩ := (F.induce (blockSet s)).exists_isNClique_cliqueNum
  let eK : Fin m ≃ (↑K : Set (blockSet s)) :=
    (Fintype.equivFinOfCardEq (by simpa [m] using hK.card_eq)).symm
  let r : Fin m → blockSet s := fun i => (eK i).val
  have rinj : Function.Injective r := Subtype.val_injective.comp eK.injective
  have r_adj (i j : Fin m) : F.Adj (r i).val (r j).val ↔ i ≠ j := by
    constructor
    · intro h he
      subst j
      exact F.ne_of_adj h rfl
    · intro h
      exact hK.isClique (eK i).property (eK j).property (fun he => h (rinj he))
  have hqsub : qset t ⊆ qset s := by
    rintro _ ⟨⟨v,hv⟩,rfl⟩
    cases v with
    | inl a => exact ⟨⟨Sum.inl a,hv⟩,rfl⟩
    | inr i => exact ⟨⟨Sum.inr (r i).val,(r i).property⟩,rfl⟩
  have hQexp : Perfect (Q.induce (qset t)) :=
    perfect_of_embedding (Q.induceHomOfLE hqsub) hQ
  let lift : A ⊕ Fin m → A ⊕ B := Sum.map id (fun i => (r i).val)
  have hlift : Function.Injective lift :=
    Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective.comp rinj⟩
  have hliftmem (x : t) : lift x.val ∈ s := by
    rcases x with ⟨x,hx⟩
    cases x with
    | inl a => exact hx
    | inr i => exact (r i).property
  let e : E ↪g J := {
    toFun := fun x => ⟨lift x.val,hliftmem x⟩
    inj' := by intro x y he; exact Subtype.ext (hlift (congrArg Subtype.val he))
    map_rel_iff' := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      change (substitute Q F).Adj (lift x) (lift y) ↔
        (substitute Q (⊤ : SimpleGraph (Fin m))).Adj x y
      cases x <;> cases y <;> try rfl
      exact r_adj _ _ }
  have hle : E.cliqueNum ≤ J.cliqueNum := cliqueNum_le_embedding e
  obtain ⟨C⟩ := perfect_colorable hF
  let g : s → t := fun x => match x with
    | ⟨Sum.inl a,ha⟩ => ⟨Sum.inl a,ha⟩
    | ⟨Sum.inr b,hb⟩ => ⟨Sum.inr (C ⟨b,hb⟩), trivial⟩
  let f : J →g E := {
    toFun := g
    map_rel' := by
      rintro ⟨x,hx⟩ ⟨y,hy⟩ hadj
      cases x with
      | inl a => cases y with
        | inl a' => exact hadj
        | inr b => exact hadj
      | inr b => cases y with
        | inl a => exact hadj
        | inr b' =>
          exact C.valid (show (F.induce (blockSet s)).Adj ⟨b,hx⟩ ⟨b',hy⟩ from hadj) }
  have hc : J.Colorable E.cliqueNum := SimpleGraph.Colorable.of_hom f (expansion_colorable Q t hQexp)
  obtain ⟨L,hL⟩ := J.exists_isNClique_cliqueNum
  have hge : J.cliqueNum ≤ E.cliqueNum := by
    rw [← hL.card_eq]
    exact hL.isClique.card_le_of_colorable hc
  exact ⟨le_antisymm hge hle, hc.mono hle⟩

lemma substitution_colorable {A B : Type} [Finite A] [Finite B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B) (s : Set (A ⊕ B))
    (hQ : Perfect (Q.induce (qset s))) (hF : Perfect (F.induce (blockSet s))) :
    ((substitute Q F).induce s).Colorable ((substitute Q F).induce s).cliqueNum :=
  (substitution_palette Q F s hQ hF).2

/-- Chudnovsky–Safra Theorem 5.1, with empty replacement allowed. -/
theorem perfect_substitute {A B : Type} [Finite A] [Finite B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B) (hQ : Perfect Q) (hF : Perfect F) :
    Perfect (substitute Q F) := by
  intro s
  exact substitution_colorable Q F s (perfect_induce hQ (qset s)) (perfect_induce hF (blockSet s))

lemma mem_graft_inl {A B : Type} (p : Finset (Option A)) (t : Finset B) (a : A) :
    Sum.inl a ∈ graft p t ↔ some a ∈ p := by
  classical
  by_cases hn : none ∈ p <;> simp [graft, hn, Finset.mem_eraseNone]

lemma mem_graft_inr {A B : Type} (p : Finset (Option A)) (t : Finset B) (b : B) :
    Sum.inr b ∈ graft p t ↔ none ∈ p ∧ b ∈ t := by
  classical
  by_cases hn : none ∈ p <;> simp [graft, hn]

/-- Exact condition needed by the checked narrowness substitution proof. -/
theorem perfect_graft {A B : Type} [Fintype A] [Fintype B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    (p : Finset (Option A)) (t : Finset B)
    (hp : Perfect (Q.induce (p : Set (Option A))))
    (ht : Perfect (F.induce (t : Set B))) :
    Perfect ((substitute Q F).induce (graft p t : Set (A ⊕ B))) := by
  classical
  let J := substitute Q F
  let u := (graft p t : Set (A ⊕ B))
  intro v
  let e : (J.induce u).induce v ↪g J :=
    (SimpleGraph.Embedding.induce (G := J) u).comp (SimpleGraph.Embedding.induce (G := J.induce u) v)
  let s : Set (A ⊕ B) := Set.range e
  let i := e.isoInduceRange
  have hsub : s ⊆ u := by rintro _ ⟨x,rfl⟩; exact x.val.property
  have hqsub : qset s ⊆ (p : Set (Option A)) := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    have hx' : x ∈ graft p t := hsub hx
    cases x with
    | inl a => exact (mem_graft_inl p t a).mp hx'
    | inr b => exact ((mem_graft_inr p t b).mp hx').1
  have hfsub : blockSet s ⊆ (t : Set B) := by
    intro b hb
    exact ((mem_graft_inr p t b).mp (hsub hb)).2
  have hQ := perfect_of_embedding (Q.induceHomOfLE hqsub) hp
  have hF := perfect_of_embedding (F.induceHomOfLE hfsub) ht
  have hc := substitution_colorable Q F s hQ hF
  rw [cliqueNum_iso i]
  exact (colorable_congr i).mpr hc

/-- Section 5's analytic closure no longer needs a conditional graft hypothesis. -/
theorem narrow_substitute {A B : Type} [Fintype A] [Fintype B]
    (Q : SimpleGraph (Option A)) (F : SimpleGraph B)
    (hQ : Narrow Q) (hF : Narrow F) : Narrow (substitute Q F) :=
  narrow_substitute_of_perfect_graft Q F hQ hF (perfect_graft Q F)

#print axioms substitution_palette
#print axioms perfect_substitute
#print axioms perfect_graft
#print axioms narrow_substitute

end BullReduction



open SimpleGraph

open scoped BigOperators
namespace BullReduction

/-- Keep all vertices outside the block, and use b to represent the block. -/
def moduleVertex {V : Type} {X : Set V} (b : X) : Option (Xᶜ : Set V) → V
  | none => b.val
  | some a => a.val

lemma moduleVertex_injective {V : Type} {X : Set V} (b : X) :
    Function.Injective (moduleVertex b) := by
  intro a c h
  cases a <;> cases c
  · rfl
  · rename_i c
    change b.val = c.val at h
    exact (c.property (h ▸ b.property)).elim
  · rename_i a
    change a.val = b.val at h
    exact (a.property (h.symm ▸ b.property)).elim
  · congr
    exact Subtype.ext h

def moduleQuotient {V : Type} (G : SimpleGraph V) {X : Set V} (b : X) :
    SimpleGraph (Option (Xᶜ : Set V)) := G.comap (moduleVertex b)

def moduleQuotientEmbedding {V : Type} (G : SimpleGraph V) {X : Set V} (b : X) :
    moduleQuotient G b ↪g G where
  toFun := moduleVertex b
  inj' := moduleVertex_injective b
  map_rel_iff' := by intro x y; rfl

lemma moduleVertex_range {V : Type} {X : Set V} (b : X) :
    Set.range (moduleVertex b) = Xᶜ ∪ {b.val} := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    cases a with
    | none => exact Or.inr rfl
    | some a => exact Or.inl a.property
  · rintro (hv | hv)
    · exact ⟨some ⟨v,hv⟩,rfl⟩
    · exact ⟨none,hv.symm⟩

noncomputable def moduleQuotientIsoInduced {V : Type} (G : SimpleGraph V)
    {X : Set V} (b : X) :
    moduleQuotient G b ≃g G.induce (Xᶜ ∪ {b.val}) := by
  have h := (moduleQuotientEmbedding G b).isoInduceRange
  change moduleQuotient G b ≃g G.induce (Set.range (moduleVertex b)) at h
  rw [moduleVertex_range b] at h
  exact h

/-- Reassemble G by substituting the induced module for none in its quotient. -/
noncomputable def moduleSubstituteIso {V : Type} (G : SimpleGraph V)
    {X : Set V} (b : X) (hX : Homogeneous G X) :
    substitute (moduleQuotient G b) (G.induce X) ≃g G := by
  classical
  refine { toEquiv := (Equiv.sumComm (Xᶜ : Set V) X).trans (Equiv.Set.sumCompl X)
           map_rel_iff' := ?_ }
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl c => rfl
    | inr c =>
      change G.Adj a.val c.val ↔ G.Adj a.val b.val
      exact homogeneous_external_adj hX a.property c.property b.property
  | inr a =>
    cases y with
    | inl c =>
      change G.Adj a.val c.val ↔ G.Adj b.val c.val
      rw [G.adj_comm a.val c.val, G.adj_comm b.val c.val]
      exact homogeneous_external_adj hX c.property a.property b.property
    | inr c => rfl

/-- Induced forbidden graphs are inherited by every induced embedding. -/
def InducedFree {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ¬ Nonempty (H ↪g G)

lemma inducedFree_of_embedding {W V U : Type} {H : SimpleGraph W}
    {G : SimpleGraph V} {J : SimpleGraph U} (e : J ↪g G)
    (h : InducedFree H G) : InducedFree H J := by
  rintro ⟨f⟩
  exact h ⟨e.comp f⟩

lemma moduleQuotient_free {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    {X : Set V} (b : X) (h : InducedFree H G) :
    InducedFree H (moduleQuotient G b) :=
  inducedFree_of_embedding (moduleQuotientEmbedding G b) h

lemma moduleBlock_free {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (X : Set V) (h : InducedFree H G) :
    InducedFree H (G.induce X) :=
  inducedFree_of_embedding (SimpleGraph.Embedding.induce (G := G) X) h

/-- We use explicit distinct module members and an outside vertex to avoid
any dependence on a particular instance of decidability for X. -/
def NontrivialProperModule {V : Type} (G : SimpleGraph V) (X : Set V) : Prop :=
  Homogeneous G X ∧ (∃ x ∈ X, ∃ y ∈ X, x ≠ y) ∧ ∃ z, z ∉ X

lemma moduleQuotient_card_lt {V : Type} [Fintype V] {X : Set V}
    [Fintype (Xᶜ : Set V)] (b : X)
    (h : ∃ x ∈ X, ∃ y ∈ X, x ≠ y) :
    Fintype.card (Option (Xᶜ : Set V)) < Fintype.card V := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  have hex : ∃ v ∈ X, v ≠ b.val := by
    by_cases he : x = b.val
    · exact ⟨y,hy,fun h => hxy (he.trans h.symm)⟩
    · exact ⟨x,hx,he⟩
  obtain ⟨v,hv,hvb⟩ := hex
  apply Fintype.card_lt_of_injective_not_surjective (moduleVertex b) (moduleVertex_injective b)
  intro hs
  obtain ⟨a,ha⟩ := hs v
  cases a with
  | none => exact hvb ha.symm
  | some a =>
    change a.val = v at ha
    exact a.property (ha.symm ▸ hv)

lemma moduleBlock_card_lt {V : Type} [Fintype V] {X : Set V} [Fintype X]
    (h : ∃ z, z ∉ X) : Fintype.card X < Fintype.card V := by
  obtain ⟨z,hz⟩ := h
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hs
  obtain ⟨a,ha⟩ := hs z
  exact hz (ha ▸ a.property)

/-- The witness form is precisely the cardinal-size condition in the paper. -/
lemma nontrivialProperModule_iff_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (X : Set V) [Fintype X] :
    NontrivialProperModule G X ↔
      Homogeneous G X ∧ 1 < Fintype.card X ∧ Fintype.card X < Fintype.card V := by
  classical
  constructor
  · rintro ⟨hm,⟨a,ha,b,hb,hab⟩,hp⟩
    refine ⟨hm, Fintype.one_lt_card_iff.mpr ⟨⟨a,ha⟩,⟨b,hb⟩,?_⟩,
      moduleBlock_card_lt hp⟩
    intro he
    exact hab (congrArg Subtype.val he)
  · rintro ⟨hm,hbig,hsmall⟩
    obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hbig
    refine ⟨hm,⟨a.val,a.property,b.val,b.property,?_⟩,?_⟩
    · exact fun he => hab (Subtype.ext he)
    · by_contra! h
      let f : V → X := fun v => ⟨v,h v⟩
      have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
      exact (Nat.not_le_of_lt hsmall) (Fintype.card_le_of_injective f hf)

/-- Narrowness is invariant under relabeling of vertices. -/
lemma narrow_of_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : Narrow G) : Narrow H := by
  classical
  intro w hw hcap
  have h := hG (fun v => w (e v)) (fun v => hw (e v)) (by
    intro s hs
    let t := s.map e.toEquiv.toEmbedding
    have hP : Perfect (H.induce (t : Set W)) := by
      let f : H.induce (t : Set W) ↪g G.induce (s : Set V) := {
        toFun := fun x => ⟨e.symm x.val, by
          have hx : x.val ∈ s.map e.toEquiv.toEmbedding := x.property
          obtain ⟨a,ha,he⟩ := Finset.mem_map.mp hx
          change e a = x.val at he
          simpa [← he] using ha⟩
        inj' := by intro x y he; apply Subtype.ext; exact e.symm.injective (congrArg Subtype.val he)
        map_rel_iff' := by intro x y; exact e.symm.map_rel_iff }
      exact perfect_of_embedding f hs
    have ht := hcap t hP
    simpa [t,Finset.sum_map] using ht)
  calc
    ∑ v : W, (w v)^2 = ∑ v : V, (w (e v))^2 := (Equiv.sum_comp e.toEquiv (fun v => (w v)^2)).symm
    _ ≤ 1 := h

lemma narrow_iso {V W : Type} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Narrow G ↔ Narrow H :=
  ⟨narrow_of_iso e,narrow_of_iso e.symm⟩

/-- Strong cardinal induction. The only required base class consists of
forbidden-induced-H-free graphs without nontrivial proper modules. -/
theorem narrow_of_module_free {W : Type} (H : SimpleGraph W)
    (hbase : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      InducedFree H G → (¬ ∃ X, NontrivialProperModule G X) → Narrow G)
    (V : Type) [Fintype V] (G : SimpleGraph V) (hG : InducedFree H G) : Narrow G := by
  classical
  have aux : ∀ n : ℕ, ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
      Fintype.card U = n → InducedFree H J → Narrow J := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U inst J hn hJ
      by_cases hm : ∃ X, NontrivialProperModule J X
      · obtain ⟨X,hX,hbig,hproper⟩ := hm
        obtain ⟨x,hx,y,hy,hxy⟩ := hbig
        let b : X := ⟨x,hx⟩
        have hQlt := moduleQuotient_card_lt b ⟨x,hx,y,hy,hxy⟩
        have hFlt := moduleBlock_card_lt (X := X) hproper
        have hQ := ih _ (hn ▸ hQlt) _ (moduleQuotient J b) rfl (moduleQuotient_free b hJ)
        have hF := ih _ (hn ▸ hFlt) _ (J.induce X) rfl (moduleBlock_free X hJ)
        exact narrow_of_iso (moduleSubstituteIso J b hX)
          (narrow_substitute (moduleQuotient J b) (J.induce X) hQ hF)
      · exact hbase U J hJ hm
  exact aux _ V G rfl hG

/-- Specialization to the exact published forbidden graph and notation. -/
theorem bull_narrow_of_module_free
    (hbase : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (¬ ErdosHajnal.bullGraph ⊴ G) →
        (¬ ∃ X, NontrivialProperModule G X) → Narrow G)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) : Narrow G :=
  narrow_of_module_free ErdosHajnal.bullGraph hbase V G hfree

lemma bull_moduleQuotient_free {V : Type} {G : SimpleGraph V} {X : Set V}
    (b : X) (h : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ¬ ErdosHajnal.bullGraph ⊴ moduleQuotient G b := moduleQuotient_free b h

lemma bull_moduleBlock_free {V : Type} {G : SimpleGraph V} (X : Set V)
    (h : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ¬ ErdosHajnal.bullGraph ⊴ G.induce X := moduleBlock_free X h

#print axioms nontrivialProperModule_iff_card
#print axioms bull_moduleQuotient_free
#print axioms bull_moduleBlock_free
#print axioms bull_narrow_of_module_free
#print axioms moduleQuotientIsoInduced
#print axioms moduleSubstituteIso
#print axioms moduleQuotient_free
#print axioms moduleBlock_free
#print axioms moduleQuotient_card_lt
#print axioms moduleBlock_card_lt
#print axioms narrow_iso
#print axioms narrow_of_module_free

end BullReduction



open SimpleGraph
open scoped Fin.NatCast

namespace BullHoleNeighbors

/-- An induced cycle, with arithmetic in Fin n implementing cyclic indexing. -/
structure IndexedHole {V : Type} (G : SimpleGraph V) (n : ℕ) [NeZero n] where
  vertex : Fin n → V
  injective : Function.Injective vertex
  adj_iff : ∀ i j, G.Adj (vertex i) (vertex j) ↔ j = i + 1 ∨ i = j + 1

/-- The five vertices are numbered as in the actual published bull definition:
a is a leaf of u, z is a leaf of y, and u,y,x form the triangle. -/
theorem bull_obstruction {V : Type} {G : SimpleGraph V}
    {a u y z x : V}
    (hinj : Function.Injective (![a,u,y,z,x] : Fin 5 → V))
    (hau : G.Adj a u) (huy : G.Adj u y) (hyz : G.Adj y z)
    (hux : G.Adj u x) (hyx : G.Adj y x)
    (hay : ¬ G.Adj a y) (haz : ¬ G.Adj a z) (hax : ¬ G.Adj a x)
    (huz : ¬ G.Adj u z) (hzx : ¬ G.Adj z x) :
    ErdosHajnal.bullGraph ⊴ G := by
  have hua := hau.symm
  have hyu := huy.symm
  have hzy := hyz.symm
  have hxu := hux.symm
  have hxy := hyx.symm
  have hya : ¬ G.Adj y a := fun h => hay h.symm
  have hza : ¬ G.Adj z a := fun h => haz h.symm
  have hxa : ¬ G.Adj x a := fun h => hax h.symm
  have hzu : ¬ G.Adj z u := fun h => huz h.symm
  have hxz : ¬ G.Adj x z := fun h => hzx h.symm
  refine ⟨{ toFun := ![a,u,y,z,x], inj' := hinj, map_rel_iff' := ?_ }⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [ErdosHajnal.bullGraph, SimpleGraph.fromEdgeSet_adj,
      hau,huy,hyz,hux,hyx,hay,haz,hax,huz,hzx,
      hua,hyu,hzy,hxu,hxy,hya,hza,hxa,hzu,hxz]

/-- If there is a consecutive selected pair and a missing index, some
consecutive selected pair is followed by a missing index. -/
theorem cyclic_boundary {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (hpair : ∃ i, P i ∧ P (i+1)) (hmiss : ∃ j, ¬ P j) :
    ∃ i, P i ∧ P (i+1) ∧ ¬ P (i+1+1) := by
  classical
  by_contra! h
  obtain ⟨i,hi,hi1⟩ := hpair
  obtain ⟨j,hj⟩ := hmiss
  have hall (k : ℕ) : P (i + (k : Fin n)) ∧ P (i + (k : Fin n) + 1) := by
    induction k with
    | zero => simpa using And.intro hi hi1
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ⟨ih.2,h _ ih.1 ih.2⟩
  have hcast : ((j-i).val : Fin n) = j-i := by
    exact Fin.cast_val_eq_self _
  have hreach := (hall (j-i).val).1
  rw [hcast, add_comm i, sub_add_cancel] at hreach
  exact hj hreach

lemma fin_small_ne_zero {n : ℕ} [NeZero n] (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (k : Fin n) ≠ 0 := by
  intro he
  have hv := congrArg Fin.val he
  have hv' : k = 0 := by simpa [Nat.mod_eq_of_lt hkn] using hv
  omega

/-- A direct form of §4.2 with noncompleteness explicit. No basicness
or perfect graph theorem is silently used. -/
theorem no_consecutive_neighbors {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) {a u : V}
    (ha : ∀ i, ¬ G.Adj a (C.vertex i)) (hau : G.Adj a u)
    (hmiss : ∃ j, ¬ G.Adj u (C.vertex j)) :
    ∀ i, ¬ (G.Adj u (C.vertex i) ∧ G.Adj u (C.vertex (i+1))) := by
  intro j hj
  obtain ⟨i,hi,hi1,hi2⟩ := cyclic_boundary (fun k => G.Adj u (C.vertex k)) ⟨j,hj⟩ hmiss
  have h01 : (1 : Fin n) ≠ 0 := fin_small_ne_zero (n := n) 1 (by omega) (by omega)
  have h02 : (1 : Fin n) + 1 ≠ 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using
      (fin_small_ne_zero (n := n) 2 (by omega) (by omega))
  have h03 : (1 : Fin n) + 1 + 1 ≠ 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two, two_add_one_eq_three] using
      (fin_small_ne_zero (n := n) 3 (by omega) (by omega))
  have hixy : i ≠ i+1 := by
    intro he
    apply h01
    exact add_left_cancel (show i + 1 = i + 0 by simpa using he.symm)
  have hiyz : i+1 ≠ i+1+1 := by
    intro he
    apply h01
    exact add_left_cancel (show i+1+1 = i+1+0 by simpa using he.symm)
  have hixz : i ≠ i+1+1 := by
    intro he
    apply h02
    exact add_left_cancel (show i+(1+1) = i+0 by simpa [add_assoc] using he.symm)
  have hxz : ¬ G.Adj (C.vertex i) (C.vertex (i+1+1)) := by
    rw [C.adj_iff]
    rintro (he | he)
    · exact hiyz he.symm
    · apply h03
      exact add_left_cancel (show i+(1+1+1) = i+0 by
        simpa [add_assoc] using he.symm)
  have hxy : G.Adj (C.vertex i) (C.vertex (i+1)) := (C.adj_iff _ _).mpr (Or.inl rfl)
  have hyz : G.Adj (C.vertex (i+1)) (C.vertex (i+1+1)) := (C.adj_iff _ _).mpr (Or.inl rfl)
  have hax (k : Fin n) : a ≠ C.vertex k := by
    intro he
    exact ha (k+1) (he ▸ (C.adj_iff k (k+1)).mpr (Or.inl rfl))
  have hux (k : Fin n) : u ≠ C.vertex k := by
    intro he
    exact ha k (he ▸ hau)
  have hne_au : a ≠ u := G.ne_of_adj hau
  have hne_xy : C.vertex i ≠ C.vertex (i+1) := fun he => hixy (C.injective he)
  have hne_yz : C.vertex (i+1) ≠ C.vertex (i+1+1) := fun he => hiyz (C.injective he)
  have hne_xz : C.vertex i ≠ C.vertex (i+1+1) := fun he => hixz (C.injective he)
  have hinj : Function.Injective (![a,u,C.vertex (i+1),C.vertex (i+1+1),C.vertex i] : Fin 5 → V) := by
    intro k l he
    fin_cases k <;> fin_cases l <;>
      simp_all [Matrix.cons_val_zero, ne_comm]
    all_goals first | exact hax _ he.symm | exact hux _ he.symm
  exact hfree (bull_obstruction hinj hau hi1 hyz hi hxy.symm
    (ha _) (ha _) (ha _) hi2 (fun h => hxz h.symm))

/-- Successor injects every selected index into the unselected indices. -/
theorem independent_cycle_card {n : ℕ} [NeZero n] (s : Finset (Fin n))
    (h : ∀ i ∈ s, i+1 ∉ s) : 2 * s.card ≤ n := by
  classical
  have hc : s.card ≤ (Finset.univ \ s).card := by
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h i hi⟩
    · intro i _ j _ he
      exact add_right_cancel he
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Paper 4.2's precise numerical consequence. -/
theorem nonneighbors_card {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) {a u : V}
    (ha : ∀ i, ¬ G.Adj a (C.vertex i)) (hau : G.Adj a u)
    (hmiss : ∃ j, ¬ G.Adj u (C.vertex j)) [DecidableRel G.Adj] :
    (n+1)/2 ≤ (Finset.univ.filter fun i : Fin n => ¬ G.Adj u (C.vertex i)).card := by
  let s := Finset.univ.filter fun i : Fin n => G.Adj u (C.vertex i)
  have hno := no_consecutive_neighbors hn C hfree ha hau hmiss
  have hcard := independent_cycle_card s (by
    intro i hi hnext
    exact hno i ⟨(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hnext).2⟩)
  have he : (Finset.univ.filter fun i : Fin n => ¬ G.Adj u (C.vertex i)) = Finset.univ \ s := by
    ext i
    simp [s]
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ s),Finset.card_univ,Fintype.card_fin]
  omega

#print axioms bull_obstruction
#print axioms cyclic_boundary
#print axioms no_consecutive_neighbors
#print axioms independent_cycle_card
#print axioms nonneighbors_card

end BullHoleNeighbors


namespace BullCompleteCenter
open BullHoleNeighbors

/-- A nonempty proper subset of a cycle has an oriented boundary. -/
theorem exists_transition {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (hp : ∃ i, P i) (hm : ∃ i, ¬ P i) : ∃ i, P i ∧ ¬ P (i+1) := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hm
  have hall (k : ℕ) : P (i + (k : Fin n)) := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact h _ ih
  have hcast : ((j-i).val : Fin n) = j-i := Fin.cast_val_eq_self _
  have hreach := hall (j-i).val
  rw [hcast, add_comm i, sub_add_cancel] at hreach
  exact hj hreach

/-- The selected boundary can be moved to indices zero and one. -/
def rotate {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (C : IndexedHole G n) (i : Fin n) : IndexedHole G n where
  vertex j := C.vertex (i+j)
  injective := fun _ _ h => add_left_cancel (C.injective h)
  adj_iff a b := by
    rw [C.adj_iff]
    simp only [add_assoc, add_right_inj]

/-- Natural-number description of cyclic adjacency, including the wraparound. -/
lemma adj_val {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n) (a b : Fin n) :
    G.Adj (C.vertex a) (C.vertex b) ↔
      b.val = a.val + 1 ∨ (a.val + 1 = n ∧ b.val = 0) ∨
      a.val = b.val + 1 ∨ (b.val + 1 = n ∧ a.val = 0) := by
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [C.adj_iff]
  simp only [Fin.ext_iff, Fin.val_add_eq_ite, hone]
  have ha := a.isLt
  have hb := b.isLt
  split <;> split <;> omega

/-- If a neighbor is followed by a non-neighbor, every cycle vertex
anticomplete to that edge must be a neighbor. Otherwise the center,
edge endpoints, and two pendant vertices induce the actual bull. -/
theorem transition_forces {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (C : IndexedHole G n) (hfree : ¬ ErdosHajnal.bullGraph ⊴ G)
    {c u : V} (hcu : c ≠ u) (huc : ¬ G.Adj u c)
    (hcOut : ∀ i, c ≠ C.vertex i) (huOut : ∀ i, u ≠ C.vertex i)
    (hc : ∀ i, G.Adj c (C.vertex i)) (a b d : Fin n)
    (hab : G.Adj (C.vertex a) (C.vertex b))
    (hua : G.Adj u (C.vertex a)) (hub : ¬ G.Adj u (C.vertex b))
    (hda : ¬ G.Adj (C.vertex d) (C.vertex a))
    (hdb : ¬ G.Adj (C.vertex d) (C.vertex b)) : G.Adj u (C.vertex d) := by
  by_contra hud
  have hab' : C.vertex a ≠ C.vertex b := G.ne_of_adj hab
  have had' : C.vertex a ≠ C.vertex d := by
    intro h
    exact hdb (h ▸ hab)
  have hbd' : C.vertex b ≠ C.vertex d := by
    intro h
    exact hda (h ▸ hab.symm)
  have hinj : Function.Injective (![u,C.vertex a,c,C.vertex d,C.vertex b] : Fin 5 → V) := by
    intro k l he
    fin_cases k <;> fin_cases l <;> simp_all [Matrix.cons_val_zero, ne_comm]
    all_goals first | exact huOut _ he.symm | exact hcOut _ he.symm
  exact hfree (bull_obstruction hinj hua (hc a).symm (hc d) hab (hc b)
    huc hud hub (fun h => hda h.symm) hdb)

/-- With a run of two neighbors ending at a missing neighbor, a remote
neighbor adjacent to neither the run nor its missing successor makes a bull. -/
theorem remote_obstruction {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (C : IndexedHole G n) (hfree : ¬ ErdosHajnal.bullGraph ⊴ G)
    {u : V} (huOut : ∀ i, u ≠ C.vertex i) (a b d e : Fin n)
    (hab : G.Adj (C.vertex a) (C.vertex b)) (hbd : G.Adj (C.vertex b) (C.vertex d))
    (had : ¬ G.Adj (C.vertex a) (C.vertex d))
    (hua : G.Adj u (C.vertex a)) (hub : G.Adj u (C.vertex b))
    (hud : ¬ G.Adj u (C.vertex d)) (hue : G.Adj u (C.vertex e))
    (hea : ¬ G.Adj (C.vertex e) (C.vertex a))
    (heb : ¬ G.Adj (C.vertex e) (C.vertex b))
    (hed : ¬ G.Adj (C.vertex e) (C.vertex d))
    (hae : a ≠ e) (hbe : b ≠ e) : False := by
  have hab' : C.vertex a ≠ C.vertex b := G.ne_of_adj hab
  have hbd' : C.vertex b ≠ C.vertex d := G.ne_of_adj hbd
  have had' : C.vertex a ≠ C.vertex d := by
    intro h
    exact hud (h ▸ hua)
  have hae' : C.vertex a ≠ C.vertex e := fun h => hae (C.injective h)
  have hbe' : C.vertex b ≠ C.vertex e := fun h => hbe (C.injective h)
  have hde' : C.vertex d ≠ C.vertex e := by
    intro h
    exact hud (h.symm ▸ hue)
  have hinj : Function.Injective (![C.vertex e,u,C.vertex b,C.vertex d,C.vertex a] : Fin 5 → V) := by
    intro k l he
    fin_cases k <;> fin_cases l <;> simp_all [Matrix.cons_val_zero, ne_comm]
    all_goals exact huOut _ he.symm
  exact hfree (bull_obstruction hinj hue.symm hub hbd hua hab.symm
    heb hed hea hud (fun h => had h.symm))

/-- A boundary implies that its two predecessors are neighbors, and a
remote neighbor yields a second bull whenever the length exceeds five. -/
theorem normalized_boundary {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n) (hfree : ¬ ErdosHajnal.bullGraph ⊴ G)
    {c u : V} (hcu : c ≠ u) (huc : ¬ G.Adj u c)
    (hcOut : ∀ i, c ≠ C.vertex i) (huOut : ∀ i, u ≠ C.vertex i)
    (hc : ∀ i, G.Adj c (C.vertex i)) (h0 : G.Adj u (C.vertex 0))
    (h1 : ¬ G.Adj u (C.vertex 1)) :
    n = 5 ∧ ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      G.Adj u (C.vertex a) ∧ G.Adj u (C.vertex b) ∧ G.Adj u (C.vertex d) := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨n-2, by omega⟩
  let e : Fin n := ⟨3, by omega⟩
  have ha : a.val = n-1 := rfl
  have hb : b.val = n-2 := rfl
  have he : e.val = 3 := rfl
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hzero : (0 : Fin n).val = 0 := rfl
  have hab : G.Adj (C.vertex b) (C.vertex a) := by
    rw [adj_val hn C, ha, hb]; omega
  have h01 : G.Adj (C.vertex 0) (C.vertex 1) := by
    rw [adj_val hn C, hzero, hone]; omega
  have hb0 : ¬ G.Adj (C.vertex b) (C.vertex 0) := by
    rw [adj_val hn C, hb, hzero]; omega
  have hb1 : ¬ G.Adj (C.vertex b) (C.vertex 1) := by
    rw [adj_val hn C, hb, hone]; omega
  have ha1 : ¬ G.Adj (C.vertex a) (C.vertex 1) := by
    rw [adj_val hn C, ha, hone]; omega
  have hu_b := transition_forces C hfree hcu huc hcOut huOut hc 0 1 b h01 h0 h1 hb0 hb1
  have hu_a : G.Adj u (C.vertex a) := by
    by_contra hna
    exact h1 (transition_forces C hfree hcu huc hcOut huOut hc b a 1 hab hu_b hna
      (fun h => hb1 h.symm) (fun h => ha1 h.symm))
  have hn5 : n = 5 := by
    by_contra hne
    have hn6 : 6 ≤ n := by omega
    have he0 : ¬ G.Adj (C.vertex e) (C.vertex 0) := by
      rw [adj_val hn C, he, hzero]; omega
    have he1 : ¬ G.Adj (C.vertex e) (C.vertex 1) := by
      rw [adj_val hn C, he, hone]; omega
    have hea : ¬ G.Adj (C.vertex e) (C.vertex a) := by
      rw [adj_val hn C, he, ha]; omega
    have ha0 : G.Adj (C.vertex a) (C.vertex 0) := by
      rw [adj_val hn C, ha, hzero]; omega
    have hue := transition_forces C hfree hcu huc hcOut huOut hc 0 1 e h01 h0 h1 he0 he1
    have hae : a ≠ e := by intro h; have hh := congrArg Fin.val h; rw [ha, he] at hh; omega
    have h0e : (0 : Fin n) ≠ e := by intro h; have hh := congrArg Fin.val h; rw [hzero, he] at hh; omega
    exact remote_obstruction C hfree huOut a 0 1 e ha0 h01 ha1 hu_a h0 h1 hue hea he0 he1 hae h0e
  refine ⟨hn5,a,b,0,?_,?_,?_,hu_a,hu_b,h0⟩
  · intro h; have hh := congrArg Fin.val h; rw [ha, hb] at hh; omega
  · intro h; have hh := congrArg Fin.val h; rw [ha, hzero] at hh; omega
  · intro h; have hh := congrArg Fin.val h; rw [hb, hzero] at hh; omega

/-- Section 4.1 with the nonempty-neighborhood consequence of basicness explicit.
The argument actually applies to every induced cycle of length at least five. -/
theorem complete_center {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n) (hfree : ¬ ErdosHajnal.bullGraph ⊴ G)
    {c u : V} (hcu : c ≠ u) (huc : ¬ G.Adj u c)
    (hcOut : ∀ i, c ≠ C.vertex i) (huOut : ∀ i, u ≠ C.vertex i)
    (hc : ∀ i, G.Adj c (C.vertex i)) (hu : ∃ i, G.Adj u (C.vertex i))
    [DecidableRel G.Adj] :
    (∀ i, G.Adj u (C.vertex i)) ∨
      (n = 5 ∧ 3 ≤ (Finset.univ.filter fun i : Fin n => G.Adj u (C.vertex i)).card) := by
  classical
  by_cases hall : ∀ i, G.Adj u (C.vertex i)
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨i,hi,hi1⟩ := exists_transition (fun j => G.Adj u (C.vertex j)) hu hall
    let D := rotate C i
    have hD0 : G.Adj u (D.vertex 0) := by simpa [D, rotate] using hi
    have hD1 : ¬ G.Adj u (D.vertex 1) := hi1
    obtain ⟨hn5,a,b,d,hab,had,hbd,hua,hub,hud⟩ := normalized_boundary hn D hfree hcu huc
      (fun j => hcOut _) (fun j => huOut _) (fun j => hc _) hD0 hD1
    refine ⟨hn5,?_⟩
    let x := i+a
    let y := i+b
    let z := i+d
    have hxy : x ≠ y := fun h => hab (add_left_cancel h)
    have hxz : x ≠ z := fun h => had (add_left_cancel h)
    have hyz : y ≠ z := fun h => hbd (add_left_cancel h)
    have hs : ({x,y,z} : Finset (Fin n)) ⊆ (Finset.univ.filter fun j => G.Adj u (C.vertex j)) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hua⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hub⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hud⟩
    have hcard : ({x,y,z} : Finset (Fin n)).card = 3 := by
      simp [hxy,hxz,hyz,Finset.card_insert_of_notMem]
    simpa [hcard] using Finset.card_le_card hs

#print axioms BullHoleNeighbors.bull_obstruction
#print axioms exists_transition
#print axioms rotate
#print axioms adj_val
#print axioms transition_forces
#print axioms remote_obstruction
#print axioms normalized_boundary
#print axioms complete_center

end BullCompleteCenter



open scoped BigOperators

namespace BullCounting

/-- Count a rectangular array and its pointwise complement by opposite axes. -/
theorem rectangular_bound {A B : Type} [Fintype A] [Fintype B]
    (x : A → B → ℝ) (r c : ℝ)
    (hr : ∀ a, r ≤ ∑ b, x a b)
    (hc : ∀ b, c ≤ ∑ a, (1 - x a b)) :
    (Fintype.card A : ℝ) * r + (Fintype.card B : ℝ) * c ≤
      (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
  have H := add_le_add
    (Finset.sum_le_sum (s := (Finset.univ : Finset A)) fun a _ => hr a)
    (Finset.sum_le_sum (s := (Finset.univ : Finset B)) fun b _ => hc b)
  rw [Finset.sum_comm (f := fun b a => (1 - x a b))] at H
  rw [← Finset.sum_add_distrib] at H
  have he (a : A) :
      (∑ b, x a b) + (∑ b, (1 - x a b)) = (Fintype.card B : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  exact H

/-- The arithmetic contradiction when the two sides each contain an odd hole. -/
theorem two_holes {m n : ℕ} (hm : 5 ≤ m) (hn : 5 ≤ n) {A B : Type}
    [Fintype A] [Fintype B] (hA : Fintype.card A = m) (hB : Fintype.card B = n)
    (x : A → B → ℝ)
    (hr : ∀ a, (n : ℝ) - 2 ≤ ∑ b, x a b)
    (hc : ∀ b, ((m : ℝ) + 1) / 2 ≤ ∑ a, (1 - x a b)) : False := by
  have H := rectangular_bound x _ _ hr hc
  rw [hA, hB] at H
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ (m : ℝ) * ((n : ℝ) - 5) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hn')
  nlinarith only [H, hm', hn', hpos]

/-- The arithmetic contradiction from the two complementary half-plus-one bounds. -/
theorem opposite_holes {A B : Type} [Fintype A] [Fintype B]
    (hA : 0 < Fintype.card A) (hB : 0 < Fintype.card B)
    (x : A → B → ℝ)
    (hr : ∀ a, ((Fintype.card B : ℝ) + 1) / 2 ≤ ∑ b, x a b)
    (hc : ∀ b, ((Fintype.card A : ℝ) + 1) / 2 ≤ ∑ a, (1 - x a b)) : False := by
  have H := rectangular_bound x _ _ hr hc
  have ha : (0 : ℝ) < Fintype.card A := by exact_mod_cast hA
  have hb : (0 : ℝ) < Fintype.card B := by exact_mod_cast hB
  nlinarith only [H, ha, hb]

#print axioms rectangular_bound
#print axioms two_holes
#print axioms opposite_holes

end BullCounting


open BullHoleNeighbors BullCompleteCenter
namespace BullCounting

private theorem sum_indicator {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ a, if p a then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  rw [← Finset.sum_filter]
  simp

/-- §4.3(1), with the two exact consequences of basicness explicit:
each vertex of M sees N, and each vertex of N misses M. -/
theorem no_two_odd_holes {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {m n : ℕ} [NeZero m] [NeZero n] (hm : 5 ≤ m) (hn : 5 ≤ n) (hmOdd : m % 2 = 1)
    (M : IndexedHole G m) (N : IndexedHole G n)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) {u : V}
    (huN : ∀ j, G.Adj u (N.vertex j)) (huM : ∀ i, ¬ G.Adj u (M.vertex i))
    (huOut : ∀ i, u ≠ M.vertex i)
    (hdisj : ∀ i j, M.vertex i ≠ N.vertex j)
    (hsee : ∀ i, ∃ j, G.Adj (M.vertex i) (N.vertex j))
    (hmiss : ∀ j, ∃ i, ¬ G.Adj (N.vertex j) (M.vertex i)) : False := by
  let x (i : Fin m) (j : Fin n) : ℝ := if G.Adj (M.vertex i) (N.vertex j) then 1 else 0
  apply two_holes hm hn (Fintype.card_fin m) (Fintype.card_fin n) x
  · intro i
    change (n : ℝ) - 2 ≤ ∑ j : Fin n, if G.Adj (M.vertex i) (N.vertex j) then (1 : ℝ) else 0
    rw [sum_indicator]
    rcases complete_center hn N hfree (huOut i) (fun h => huM i h.symm)
        (fun j => G.ne_of_adj (huN j)) (hdisj i) huN (hsee i) with h | ⟨he,h⟩
    · simp [h]
    · have h' : (3 : ℝ) ≤ ((Finset.univ.filter
          fun j : Fin n => G.Adj (M.vertex i) (N.vertex j)).card : ℝ) := by exact_mod_cast h
      have he' : (n : ℝ) = 5 := by exact_mod_cast he
      linarith only [h', he']
  · intro j
    have H := nonneighbors_card hm M hfree huM (huN j) (hmiss j)
    have hsum : (∑ i, (1 - x i j)) =
        ∑ i : Fin m, if ¬ G.Adj (N.vertex j) (M.vertex i) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : G.Adj (M.vertex i) (N.vertex j)
      · simp [x, h, h.symm]
      · have nh : ¬ G.Adj (N.vertex j) (M.vertex i) := fun h' => h h'.symm
        simp [x, h, nh]
    rw [hsum, sum_indicator]
    have h' : (((m+1)/2 : ℕ) : ℝ) ≤ ((Finset.univ.filter
        fun i : Fin m => ¬ G.Adj (N.vertex j) (M.vertex i)).card : ℝ) := by exact_mod_cast H
    have eq : 2 * ((m+1)/2) = m+1 := by omega
    have eq' : (2 : ℝ) * (((m+1)/2 : ℕ) : ℝ) = (m : ℝ)+1 := by exact_mod_cast eq
    linarith

#print axioms no_two_odd_holes
end BullCounting

open SimpleGraph

namespace BullCounting

private def bullPerm : Fin 5 ≃ Fin 5 where
  toFun := ![2,0,3,1,4]
  invFun := ![1,3,0,2,4]
  left_inv := by intro i; fin_cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

/-- Swap the leaf and triangle roles to exhibit the bull's self-complementarity. -/
def bullComplIso : ErdosHajnal.bullGraph ≃g ErdosHajnal.bullGraphᶜ where
  toEquiv := bullPerm
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [bullPerm, SimpleGraph.compl_adj, ErdosHajnal.bullGraph, SimpleGraph.fromEdgeSet_adj]

theorem bullFree_compl {V : Type} {G : SimpleGraph V}
    (h : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ¬ ErdosHajnal.bullGraph ⊴ Gᶜ := by
  rintro ⟨f⟩
  exact h ⟨SimpleGraph.Embedding.complEquiv.symm (f.comp bullComplIso.symm.toEmbedding)⟩

#print axioms bullComplIso
#print axioms bullFree_compl

end BullCounting

namespace BullCounting

/-- §4.3(2): a long hole on the neighbor side cannot coexist with a long
antihole on the nonneighbor side when basicness supplies the local witnesses. -/
theorem no_long_mixed_holes {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {m n : ℕ} [NeZero m] [NeZero n] (hm : 6 ≤ m) (hn : 6 ≤ n)
    (M : IndexedHole Gᶜ m) (N : IndexedHole G n)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) {u : V}
    (huN : ∀ j, G.Adj u (N.vertex j)) (huM : ∀ i, Gᶜ.Adj u (M.vertex i))
    (hdisj : ∀ i j, M.vertex i ≠ N.vertex j)
    (hseeN : ∀ i, ∃ j, G.Adj (M.vertex i) (N.vertex j))
    (hseeM : ∀ j, ∃ i, Gᶜ.Adj (N.vertex j) (M.vertex i)) : False := by
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin n := ⟨0, by omega⟩
  have hncenter := complete_center (by omega : 5 ≤ n) N hfree
    (Gᶜ.ne_of_adj (huM i)) (fun h => ((G.compl_adj _ _).mp (huM i)).2 h.symm)
    (fun k => G.ne_of_adj (huN k)) (hdisj i) huN (hseeN i)
  have hmcenter := complete_center (by omega : 5 ≤ m) M (bullFree_compl hfree)
    (G.ne_of_adj (huN j)) (fun h => ((G.compl_adj _ _).mp h).2 (huN j).symm)
    (fun k => Gᶜ.ne_of_adj (huM k)) (fun k => (hdisj k j).symm) huM (hseeM j)
  rcases hncenter with h | ⟨h,_⟩
  · rcases hmcenter with h' | ⟨h',_⟩
    · exact ((G.compl_adj _ _).mp (h' i)).2 (h j).symm
    · omega
  · omega

/-- §4.3 final case: a hole on the nonneighbor side and an antihole on
the neighbor side give contradictory lower bounds by counting opposite pairs. -/
theorem no_opposite_odd_holes {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel Gᶜ.Adj] {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 5 ≤ m) (hn : 5 ≤ n) (hmOdd : m % 2 = 1) (hnOdd : n % 2 = 1)
    (M : IndexedHole G m) (N : IndexedHole Gᶜ n)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) {u : V}
    (huN : ∀ j, G.Adj u (N.vertex j)) (huM : ∀ i, Gᶜ.Adj u (M.vertex i))
    (hdisj : ∀ i j, M.vertex i ≠ N.vertex j)
    (hmissM : ∀ j, ∃ i, ¬ G.Adj (N.vertex j) (M.vertex i))
    (hmissN : ∀ i, ∃ j, ¬ Gᶜ.Adj (M.vertex i) (N.vertex j)) : False := by
  let x (i : Fin m) (j : Fin n) : ℝ := if G.Adj (M.vertex i) (N.vertex j) then 1 else 0
  apply opposite_holes (by simpa using (show 0 < m by omega))
    (by simpa using (show 0 < n by omega)) x
  · intro i
    have H := nonneighbors_card hn N (bullFree_compl hfree)
      (fun j h => ((G.compl_adj _ _).mp h).2 (huN j)) (huM i) (hmissN i)
    simp only [Fintype.card_fin]
    have hsum : (∑ j, x i j) =
        ∑ j : Fin n, if ¬ Gᶜ.Adj (M.vertex i) (N.vertex j) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [x, G.compl_adj, hdisj i j]
    rw [hsum, sum_indicator]
    have h' : (((n+1)/2 : ℕ) : ℝ) ≤ ((Finset.univ.filter
        fun j : Fin n => ¬ Gᶜ.Adj (M.vertex i) (N.vertex j)).card : ℝ) := by exact_mod_cast H
    have eq : 2 * ((n+1)/2) = n+1 := by omega
    have eq' : (2 : ℝ) * (((n+1)/2 : ℕ) : ℝ) = (n : ℝ)+1 := by exact_mod_cast eq
    linarith
  · intro j
    have H := nonneighbors_card hm M hfree
      (fun i => ((G.compl_adj _ _).mp (huM i)).2) (huN j) (hmissM j)
    simp only [Fintype.card_fin]
    have hsum : (∑ i, (1 - x i j)) =
        ∑ i : Fin m, if ¬ G.Adj (N.vertex j) (M.vertex i) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : G.Adj (M.vertex i) (N.vertex j)
      · simp [x, h, h.symm]
      · have nh : ¬ G.Adj (N.vertex j) (M.vertex i) := fun h' => h h'.symm
        simp [x, h, nh]
    rw [hsum, sum_indicator]
    have h' : (((m+1)/2 : ℕ) : ℝ) ≤ ((Finset.univ.filter
        fun i : Fin m => ¬ G.Adj (N.vertex j) (M.vertex i)).card : ℝ) := by exact_mod_cast H
    have eq : 2 * ((m+1)/2) = m+1 := by omega
    have eq' : (2 : ℝ) * (((m+1)/2 : ℕ) : ℝ) = (m : ℝ)+1 := by exact_mod_cast eq
    linarith

#print axioms no_long_mixed_holes
#print axioms no_opposite_odd_holes

end BullCounting



open SimpleGraph BullHoleNeighbors
open scoped Fin.NatCast

namespace BullCounting

private theorem double5_injective : Function.Injective (fun i : Fin 5 => 2 * i) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

/-- An induced 5-cycle remains an induced 5-cycle in the complement,
using the cyclic order 0, 2, 4, 1, 3. -/
def indexedFiveCompl {V : Type} {G : SimpleGraph V} (C : IndexedHole G 5) :
    IndexedHole Gᶜ 5 where
  vertex i := C.vertex (2 * i)
  injective := C.injective.comp double5_injective
  adj_iff := by
    intro i j
    rw [G.compl_adj, C.adj_iff]
    have hn : C.vertex (2 * i) ≠ C.vertex (2 * j) ↔ i ≠ j := by
      exact not_congr (C.injective.comp double5_injective).eq_iff
    rw [hn]
    fin_cases i <;> fin_cases j <;> decide

#print axioms indexedFiveCompl
end BullCounting



namespace BullCounting

/-- An induced odd hole in a specified side of a pivot. -/
def OddOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ (n : ℕ) (nz : NeZero n) (C : @IndexedHole V G n nz),
    5 ≤ n ∧ n % 2 = 1 ∧ ∀ i, C.vertex i ∈ S

/-- No odd hole has both a center and an anticenter. They are
automatically outside the cycle, by irreflexivity and the cycle edges. -/
def NoOddCentres {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (n : ℕ) [NeZero n] (C : IndexedHole G n), 5 ≤ n → n % 2 = 1 →
    ∀ c a, (∀ i, G.Adj c (C.vertex i)) → (∀ i, ¬ G.Adj a (C.vertex i)) → False

def posSide {V : Type} (G : SimpleGraph V) (u : V) : Set V := {v | G.Adj u v}
def negSide {V : Type} (G : SimpleGraph V) (u : V) : Set V := {v | Gᶜ.Adj u v}

private theorem other_side_ne {V : Type} {G : SimpleGraph V} {u a b : V}
    (ha : Gᶜ.Adj u a) (hb : G.Adj u b) : a ≠ b := by
  intro h
  exact ((G.compl_adj _ _).mp ha).2 (h.symm ▸ hb)

private theorem mustSee {V : Type} {G : SimpleGraph V} (h : NoOddCentres G)
    {n : ℕ} [NeZero n] (C : IndexedHole G n) (hn : 5 ≤ n) (ho : n % 2 = 1)
    {u : V} (hu : ∀ i, G.Adj u (C.vertex i)) (v : V) :
    ∃ i, G.Adj v (C.vertex i) := by
  by_contra! hm
  exact h n C hn ho u v hu hm

private theorem mustMiss {V : Type} {G : SimpleGraph V} (h : NoOddCentres G)
    {n : ℕ} [NeZero n] (C : IndexedHole G n) (hn : 5 ≤ n) (ho : n % 2 = 1)
    {u : V} (hu : ∀ i, ¬ G.Adj u (C.vertex i)) (v : V) :
    ∃ i, ¬ G.Adj v (C.vertex i) := by
  by_contra! hm
  exact h n C hn ho v u hm hu

theorem no_same_pair {V : Type} {G : SimpleGraph V}
    (hb : NoOddCentres G) (hf : ¬ ErdosHajnal.bullGraph ⊴ G) {u : V}
    (hn : OddOn G (posSide G u)) (hm : OddOn G (negSide G u)) : False := by
  classical
  rcases hm with ⟨m,nzm,M,hm,hmo,huM⟩
  rcases hn with ⟨n,nzn,N,hn,hno,huN⟩
  letI := nzm
  letI := nzn
  have ha (i : Fin m) : ¬ G.Adj u (M.vertex i) := ((G.compl_adj _ _).mp (huM i)).2
  exact no_two_odd_holes hm hn hmo M N hf huN ha
    (fun i => Gᶜ.ne_of_adj (huM i))
    (fun i j => other_side_ne (huM i) (huN j))
    (fun i => mustSee hb N hn hno huN (M.vertex i))
    (fun j => mustMiss hb M hm hmo ha (N.vertex j))

private theorem flip_short {V : Type} {G : SimpleGraph V} {S : Set V}
    {n : ℕ} [NeZero n] (C : IndexedHole G n) (hshort : n = 5)
    (hS : ∀ i, C.vertex i ∈ S) : OddOn Gᶜ S := by
  subst n
  exact ⟨5, inferInstance, indexedFiveCompl C, by decide, by decide, fun i => hS (2 * i)⟩

/-- The four possible pairs of odd holes or antiholes on opposite sides
of a pivot all contradict basicness in a bull-free graph. -/
theorem one_side_has_no_odd_obstructions {V : Type} {G : SimpleGraph V}
    (hb : NoOddCentres G) (hbc : NoOddCentres Gᶜ)
    (hf : ¬ ErdosHajnal.bullGraph ⊴ G) (u : V) :
    (¬ OddOn G (posSide G u) ∧ ¬ OddOn Gᶜ (posSide G u)) ∨
    (¬ OddOn G (negSide G u) ∧ ¬ OddOn Gᶜ (negSide G u)) := by
  classical
  by_contra H
  have hgc := bullFree_compl hf
  have hs₁ : posSide Gᶜ u = negSide G u := rfl
  have hs₂ : negSide Gᶜ u = posSide G u := by unfold negSide posSide; rw [compl_compl]
  have unpack (S : Set V) (hs : ¬ (¬ OddOn G S ∧ ¬ OddOn Gᶜ S)) :
      OddOn G S ∨ OddOn Gᶜ S := by
    by_cases h : OddOn G S
    · exact Or.inl h
    · right
      by_contra h'
      exact hs ⟨h,h'⟩
  have hp := unpack (posSide G u) (fun h => H (Or.inl h))
  have hm := unpack (negSide G u) (fun h => H (Or.inr h))
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · exact no_same_pair hb hf hp hm
  · rcases hp with ⟨n,nzn,N,hn,hno,huN⟩
    rcases hm with ⟨m,nzm,M,hm,hmo,huM⟩
    letI := nzn
    letI := nzm
    by_cases sn : n = 5
    · have hp' := flip_short N sn huN
      rw [← hs₂] at hp'
      have hm' : OddOn Gᶜ (posSide Gᶜ u) := ⟨m,nzm,M,hm,hmo,huM⟩
      exact no_same_pair hbc hgc hm' hp'
    by_cases sm : m = 5
    · have hm' := flip_short M sm huM
      rw [compl_compl] at hm'
      exact no_same_pair hb hf ⟨n,nzn,N,hn,hno,huN⟩ hm'
    exact no_long_mixed_holes (by omega) (by omega) M N hf huN huM
      (fun i j => other_side_ne (huM i) (huN j))
      (fun i => mustSee hb N hn hno huN (M.vertex i))
      (fun j => mustSee hbc M hm hmo huM (N.vertex j))
  · rcases hp with ⟨n,nzn,N,hn,hno,huN⟩
    rcases hm with ⟨m,nzm,M,hm,hmo,huM⟩
    letI := nzn
    letI := nzm
    exact no_opposite_odd_holes hm hn hmo hno M N hf huN huM
      (fun i j => other_side_ne (huM i) (huN j))
      (fun j => mustMiss hb M hm hmo (fun i => ((G.compl_adj _ _).mp (huM i)).2) (N.vertex j))
      (fun i => mustMiss hbc N hn hno (fun j h => ((G.compl_adj _ _).mp h).2 (huN j)) (M.vertex i))
  · rw [← hs₂] at hp
    rw [← hs₁] at hm
    exact no_same_pair hbc hgc hm hp

#print axioms one_side_has_no_odd_obstructions
end BullCounting



open SimpleGraph BullHoleNeighbors
open scoped Fin.NatCast

namespace BullReduction

/-- Translate the platform's chromatic-number formulation to the local coloring API. -/
theorem perfect_of_platform_perfect {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : StrongPerfectGraph.Main.IsPerfect G) : Perfect G := by
  intro s
  apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
  rw [h s]

/-- Put the platform's induced-cycle listing into the indexed form used by §4. -/
def indexedHoleOfPlatform {V : Type} {G : SimpleGraph V} {c : List V}
    [NeZero c.length] (h : StrongPerfectGraph.Main.IsHole G c) :
    IndexedHole G c.length where
  vertex := c.get
  injective := List.nodup_iff_injective_get.mp h.2.1
  adj_iff := by
    intro i j
    rw [h.2.2 i j]
    have hOne : (1 : Fin c.length).val = 1 := by
      change 1 % c.length = 1
      exact Nat.mod_eq_of_lt (by have := h.1; omega)
    simp only [Fin.ext_iff, Fin.val_add, hOne]
    tauto

#print axioms perfect_of_platform_perfect
#print axioms indexedHoleOfPlatform
end BullReduction




namespace BullReduction

open scoped BigOperators

/-- The arithmetic induction step underlying Chudnovsky–Safra §4.4.
All graph-specific hypotheses about perfect induced subgraphs are external:
a pivot-plus-neighborhood is admissible, adding the isolated pivot
preserves admissibility on nonneighbors, and the nonneighbors are narrow. -/
theorem narrow_pivot_step {V : Type} [DecidableEq V]
    (H : Finset V → Prop) (u : V) (N M : Finset V)
    (huN : u ∉ N) (huM : u ∉ M) (hNM : Disjoint N M)
    (hN : H (insert u N))
    (hpair : ∀ v ∈ N ∪ M, H ({u, v} : Finset V))
    (hext : ∀ S ⊆ M, H S → H (insert u S))
    (hM : ∀ v : V → ℝ, (∀ a, 0 ≤ v a) →
      (∀ S ⊆ M, H S → (∑ a ∈ S, v a) ≤ 1) →
      (∑ a ∈ M, (v a)^2) ≤ 1)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hmax : ∀ v ∈ N, w v ≤ w u)
    (hfeas : ∀ S ⊆ insert u (N ∪ M), H S → (∑ v ∈ S, w v) ≤ 1) :
    (∑ v ∈ insert u (N ∪ M), (w v)^2) ≤ 1 := by
  have hu : u ∉ N ∪ M := by simp [huN, huM]
  have hNw := hfeas (insert u N) (Finset.insert_subset_insert u Finset.subset_union_left) hN
  rw [Finset.sum_insert huN] at hNw
  have hwu : w u ≤ 1 :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun v _ ↦ hw v))) hNw
  rw [Finset.sum_insert hu, Finset.sum_union hNM]
  by_cases he : w u = 1
  · have hz (v : V) (hv : v ∈ N ∪ M) : w v = 0 := by
      have hh := hfeas ({u, v} : Finset V)
        (Finset.insert_subset_insert u (Finset.singleton_subset_iff.mpr hv)) (hpair v hv)
      have huv : u ≠ v := fun q ↦ hu (q ▸ hv)
      rw [Finset.sum_insert (by simpa using huv), Finset.sum_singleton, he] at hh
      linarith [hw v]
    have hn0 : (∑ v ∈ N, (w v)^2) = 0 :=
      Finset.sum_eq_zero (fun v hv ↦ by simp [hz v (Finset.mem_union.mpr (Or.inl hv))])
    have hm0 : (∑ v ∈ M, (w v)^2) = 0 :=
      Finset.sum_eq_zero (fun v hv ↦ by simp [hz v (Finset.mem_union.mpr (Or.inr hv))])
    simp [he, hn0, hm0]
  have hd : 0 < 1-w u := sub_pos.mpr (lt_of_le_of_ne hwu he)
  let f (v : V) := w v/(1-w u)
  have hm := hM f (fun a ↦ div_nonneg (hw a) hd.le) (fun S hSM hS ↦ by
    have hh := hfeas (insert u S)
      (Finset.insert_subset_insert u (hSM.trans Finset.subset_union_right)) (hext S hSM hS)
    rw [Finset.sum_insert (fun h ↦ huM (hSM h))] at hh
    dsimp [f]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hd).mpr (by linarith))
  have hm' : (∑ a ∈ M, (w a)^2) ≤ (1-w u)^2 := by
    dsimp [f] at hm
    simp_rw [div_pow] at hm
    rw [← Finset.sum_div] at hm
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hd 2)).mp hm
  have hn : (∑ a ∈ N, (w a)^2) ≤ w u*(1-w u) := by
    calc
      _ ≤ ∑ a ∈ N, w u * w a := Finset.sum_le_sum (fun a ha ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hmax a ha) (hw a))
      _ = w u * ∑ a ∈ N, w a := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hw u)
  nlinarith [mul_nonneg (hw u) hd.le]

end BullReduction

#print axioms BullReduction.narrow_pivot_step

namespace BullReduction

open scoped BigOperators

/-- A hereditary family with the paper's pivot property is narrow on every
finite induced vertex set. This separates the analytic weights completely
from the existence of perfect neighborhoods or complementary neighborhoods. -/
theorem hereditary_narrow_of_pivot_property {V : Type} [DecidableEq V]
    (H : Finset V → Prop)
    (hpair : ∀ a b, H ({a,b} : Finset V))
    (hstruct : ∀ (S : Finset V) (u : V), u ∈ S →
      ∃ (N M : Finset V), Disjoint N M ∧ u ∉ N ∧ u ∉ M ∧
        S = insert u (N ∪ M) ∧ H (insert u N) ∧
        (∀ P ⊆ M, H P → H (insert u P))) :
    ∀ (S : Finset V) (w : V → ℝ), (∀ v, 0 ≤ w v) →
      (∀ P ⊆ S, H P → (∑ v ∈ P, w v) ≤ 1) →
      (∑ v ∈ S, (w v)^2) ≤ 1 := by
  intro S
  induction S using Finset.strongInductionOn
  rename_i S IH
  intro w hw hfeas
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image S w hS
    obtain ⟨N,M,hNM,huN,huM,hs,hN,hExt⟩ := hstruct S u hu
    have hMsub : M ⊆ S := by
      intro a ha
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr ha))
    have hMs : M ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hMsub,fun eq ↦ huM (eq.symm ▸ hu)⟩
    rw [hs]
    apply narrow_pivot_step H u N M huN huM hNM hN
      (fun v _ ↦ hpair u v) hExt (IH M hMs) w hw
    · intro v hv
      apply hmax
      rw [hs]
      exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl hv))
    · intro P hps hp
      rw [← hs] at hps
      exact hfeas P hps hp
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end BullReduction

#print axioms BullReduction.hereditary_narrow_of_pivot_property
/- Graph-to-weights bridge for Chudnovsky–Safra §4.4. -/
namespace BullReduction

open SimpleGraph
open scoped BigOperators

noncomputable def pivotInsertEquiv {V : Type} [DecidableEq V]
    (P : Finset V) (u : V) (hu : u ∉ P) :
    (↑P : Set V) ⊕ Unit ≃ (↑(insert u P) : Set V) :=
  Equiv.ofBijective
    (fun x => match x with
      | .inl v => ⟨v.val, Finset.mem_insert_of_mem v.property⟩
      | .inr _ => ⟨u, Finset.mem_insert_self u P⟩)
    (by
      constructor
      · intro x y he
        cases x with
        | inl x =>
          cases y with
          | inl y =>
            have hxy : x.val = y.val := congrArg (fun z : (↑(insert u P) : Set V) => z.val) he
            exact congrArg Sum.inl (Subtype.ext hxy)
          | inr y =>
            have hxu : x.val = u := congrArg Subtype.val he
            exact (hu (hxu ▸ x.property)).elim
        | inr x =>
          cases y with
          | inl y =>
            have huy : u = y.val := congrArg Subtype.val he
            exact (hu (huy.symm ▸ y.property)).elim
          | inr y => exact congrArg Sum.inr (Subsingleton.elim x y)
      · intro x
        rcases Finset.mem_insert.mp x.property with h | h
        · exact ⟨.inr (), Subtype.ext h.symm⟩
        · exact ⟨.inl ⟨x.val,h⟩, rfl⟩)

lemma perfect_insert_anticomplete {V : Type} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset V) (u : V) (hu : u ∉ P)
    (hP : Perfect (G.induce (↑P : Set V)))
    (ha : ∀ v ∈ P, ¬ G.Adj u v) :
    Perfect (G.induce (↑(insert u P) : Set V)) := by
  let e : (G.induce (↑P : Set V) ⊕g (⊥ : SimpleGraph Unit)) ≃g
      G.induce (↑(insert u P) : Set V) := {
    toEquiv := pivotInsertEquiv P u hu
    map_rel_iff' := by
      rintro (a | a) (b | b)
      · rfl
      · change G.Adj a.val u ↔ (G.induce (↑P : Set V) ⊕g (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inr b)
        simp [ha a.val a.property, G.adj_comm]
      · change G.Adj u b.val ↔ (G.induce (↑P : Set V) ⊕g (⊥ : SimpleGraph Unit)).Adj (.inr a) (.inl b)
        simp [ha b.val b.property]
      · change G.Adj u u ↔ False
        exact iff_false_intro (G.irrefl) }
  exact (perfect_iso e).mp (perfect_sum hP (perfect_subsingleton _))

lemma perfect_insert_complete {V : Type} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset V) (u : V) (hu : u ∉ P)
    (hP : Perfect (G.induce (↑P : Set V)))
    (ha : ∀ v ∈ P, G.Adj u v) :
    Perfect (G.induce (↑(insert u P) : Set V)) := by
  classical
  let e : graphJoin (G.induce (↑P : Set V)) (⊥ : SimpleGraph Unit) ≃g
      G.induce (↑(insert u P) : Set V) := {
    toEquiv := pivotInsertEquiv P u hu
    map_rel_iff' := by
      rintro (a | a) (b | b)
      · change G.Adj a.val b.val ↔
          (graphJoin (G.induce (↑P : Set V)) (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inl b)
        simp only [graphJoin, SimpleGraph.compl_adj, SimpleGraph.sum_adj_inl]
        constructor
        · intro h
          exact ⟨fun he => G.ne_of_adj h (congrArg Subtype.val (Sum.inl.inj he)),
            fun hn => hn.2 h⟩
        · rintro ⟨hne, hn⟩
          by_contra h
          exact hn ⟨fun he => hne (congrArg Sum.inl he), h⟩
      · change G.Adj a.val u ↔
          (graphJoin (G.induce (↑P : Set V)) (⊥ : SimpleGraph Unit)).Adj (.inl a) (.inr b)
        simp [graphJoin, SimpleGraph.compl_adj, (ha a.val a.property).symm]
      · change G.Adj u b.val ↔
          (graphJoin (G.induce (↑P : Set V)) (⊥ : SimpleGraph Unit)).Adj (.inr a) (.inl b)
        simp [graphJoin, SimpleGraph.compl_adj, ha b.val b.property]
      · change G.Adj u u ↔
          (graphJoin (G.induce (↑P : Set V)) (⊥ : SimpleGraph Unit)).Adj (.inr a) (.inr b)
        have h : a = b := Subsingleton.elim _ _
        subst b
        simp }
  exact (perfect_iso e).mp (perfect_join hP (perfect_subsingleton _))

lemma perfect_pair {V : Type} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : Perfect (G.induce (↑({u,v} : Finset V) : Set V)) := by
  by_cases huv : u = v
  · subst v
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self u)]
    exact perfect_singleton G u
  have hn : u ∉ ({v} : Finset V) := by simpa using huv
  by_cases h : G.Adj u v
  · exact perfect_insert_complete G {v} u hn (perfect_singleton G v)
      (by intro x hx; simpa using (Finset.mem_singleton.mp hx) ▸ h)
  · exact perfect_insert_anticomplete G {v} u hn (perfect_singleton G v)
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact h)

noncomputable def pivotNeighbors {V : Type} (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter (fun v => G.Adj u v)

noncomputable def pivotNonneighbors {V : Type} (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter (fun v => v ≠ u ∧ ¬ G.Adj u v)

theorem narrow_of_perfect_pivot_sides {V : Type} [Fintype V] (G : SimpleGraph V)
    (hside : ∀ (S : Finset V) (u : V), u ∈ S →
      Perfect (G.induce (↑(pivotNeighbors G S u) : Set V)) ∨
      Perfect (G.induce (↑(pivotNonneighbors G S u) : Set V))) :
    Narrow G := by
  classical
  let H : Finset V → Prop := fun P => Perfect (G.induce (↑P : Set V))
  intro w hw hfeas
  apply hereditary_narrow_of_pivot_property H (perfect_pair G) ?_
    Finset.univ w hw (fun P _ hp => hfeas P hp)
  intro S u hu
  let N := pivotNeighbors G S u
  let M := pivotNonneighbors G S u
  have hn (v : V) : v ∈ N ↔ v ∈ S ∧ G.Adj u v := by
    simp [N, pivotNeighbors]
  have hm (v : V) : v ∈ M ↔ v ∈ S ∧ v ≠ u ∧ ¬ G.Adj u v := by
    simp [M, pivotNonneighbors]
  have huN : u ∉ N := fun h => G.irrefl ((hn u).mp h).2
  have huM : u ∉ M := fun h => ((hm u).mp h).2.1 rfl
  have hNM : Disjoint N M := Finset.disjoint_left.mpr
    (fun v hvN hvM => ((hm v).mp hvM).2.2 ((hn v).mp hvN).2)
  have heq : S = insert u (N ∪ M) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, hn, hm]
    by_cases h : v = u
    · subst v; simp [hu]
    · by_cases ha : G.Adj u v <;> simp [h, ha]
  rcases hside S u hu with h | h
  · refine ⟨N,M,hNM,huN,huM,heq,?_,?_⟩
    · exact perfect_insert_complete G N u huN h (fun v hv => ((hn v).mp hv).2)
    · intro P hPM hp
      exact perfect_insert_anticomplete G P u (fun h => huM (hPM h)) hp
        (fun v hv => ((hm v).mp (hPM hv)).2.2)
  · refine ⟨M,N,hNM.symm,huM,huN,by simpa [Finset.union_comm] using heq,?_,?_⟩
    · exact perfect_insert_anticomplete G M u huM h (fun v hv => ((hm v).mp hv).2.2)
    · intro P hPN hp
      exact perfect_insert_complete G P u (fun h => huN (hPN h)) hp
        (fun v hv => ((hn v).mp (hPN hv)).2)

#print axioms perfect_insert_anticomplete
#print axioms perfect_insert_complete
#print axioms perfect_pair
#print axioms narrow_of_perfect_pivot_sides

end BullReduction


namespace BullReduction
open SimpleGraph

/-- All remaining structure is confined to the two neighborhoods in induced
subgraphs of module-free bull-free graphs. -/
theorem bull_narrow_of_module_free_perfect_pivots
    (hbase : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (¬ ErdosHajnal.bullGraph ⊴ G) →
      (¬ ∃ X, NontrivialProperModule G X) →
      ∀ (S : Finset V) (u : V), u ∈ S →
        Perfect (G.induce (↑(pivotNeighbors G S u) : Set V)) ∨
        Perfect (G.induce (↑(pivotNonneighbors G S u) : Set V)))
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) : Narrow G := by
  apply bull_narrow_of_module_free _ G hfree
  intro W _ H hH hM
  exact narrow_of_perfect_pivot_sides H (hbase W H hH hM)

#print axioms bull_narrow_of_module_free_perfect_pivots

end BullReduction



namespace BullCounting

/-- An induced embedding preserves the complete cyclic adjacency listing. -/
def indexedMap {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    [NeZero n] (f : G ↪g H) (C : IndexedHole G n) : IndexedHole H n where
  vertex := f ∘ C.vertex
  injective := f.injective.comp C.injective
  adj_iff := by
    intro i j
    rw [Function.comp_apply, Function.comp_apply, f.map_adj_iff, C.adj_iff]

def induceEmbedding {V : Type} (G : SimpleGraph V) (S : Set V) : G.induce S ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

theorem noOddCentres_of_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (h : NoOddCentres H) : NoOddCentres G := by
  intro n _ C hn ho c a hc ha
  apply h n (indexedMap f C) hn ho (f c) (f a)
  · intro i
    exact f.map_adj_iff.mpr (hc i)
  · intro i hi
    exact ha i (f.map_adj_iff.mp hi)

private theorem oddOn_from_list_hole {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H ↪g G) {S : Set V} (hf : ∀ x, f x ∈ S)
    {c : List W} (hc : StrongPerfectGraph.Main.IsHole H c) (ho : ¬ Even c.length) :
    OddOn G S := by
  have hn : 4 ≤ c.length := hc.1
  have hOdd : c.length % 2 = 1 := by rw [Nat.even_iff] at ho; omega
  letI : NeZero c.length := ⟨by omega⟩
  exact ⟨c.length, inferInstance, indexedMap f (BullReduction.indexedHoleOfPlatform hc),
    by omega, hOdd, fun i => hf (c.get i)⟩

/-- Lift the absence of odd holes on both graph orientations into the
canonical platform definition for the corresponding induced graph. -/
theorem berge_of_no_oddOn {V : Type} (G : SimpleGraph V) (S : Set V)
    (h : ¬ OddOn G S ∧ ¬ OddOn Gᶜ S) : StrongPerfectGraph.Main.IsBerge (G.induce S) := by
  constructor
  · intro c hc
    by_contra hn
    exact h.1 (oddOn_from_list_hole (induceEmbedding G S) (fun v => v.property) hc hn)
  · intro c hc
    by_contra hn
    exact h.2 (oddOn_from_list_hole
      (SimpleGraph.Embedding.complEquiv (induceEmbedding G S))
      (fun v => v.property) hc hn)

/-- §4.3: one pivot neighborhood induces a perfect graph. The named
platform theorem is supplied explicitly to make this locally axiom-auditable. -/
theorem perfect_one_side
    (spgt : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      StrongPerfectGraph.Main.IsPerfect G ↔ StrongPerfectGraph.Main.IsBerge G)
    {V : Type} [Fintype V] (G : SimpleGraph V) (u : V)
    (hb : NoOddCentres G) (hbc : NoOddCentres Gᶜ)
    (hf : ¬ ErdosHajnal.bullGraph ⊴ G) :
    BullReduction.Perfect (G.induce (posSide G u)) ∨
    BullReduction.Perfect (G.induce (negSide G u)) := by
  classical
  rcases one_side_has_no_odd_obstructions hb hbc hf u with h | h
  · left
    apply BullReduction.perfect_of_platform_perfect
    exact (spgt _ _).mpr (berge_of_no_oddOn G _ h)
  · right
    apply BullReduction.perfect_of_platform_perfect
    exact (spgt _ _).mpr (berge_of_no_oddOn G _ h)

#print axioms noOddCentres_of_embedding
#print axioms berge_of_no_oddOn
#print axioms perfect_one_side

end BullCounting



namespace BullCounting

/-- §4.4: apply §4.3 inside each induced vertex set, and then use the
checked weighted induction. -/
theorem narrow_of_basic
    (spgt : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      StrongPerfectGraph.Main.IsPerfect G ↔ StrongPerfectGraph.Main.IsBerge G)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hb : NoOddCentres G) (hbc : NoOddCentres Gᶜ)
    (hf : ¬ ErdosHajnal.bullGraph ⊴ G) : BullReduction.Narrow G := by
  classical
  apply BullReduction.narrow_of_perfect_pivot_sides G
  intro S u hu
  let T : Set V := ↑S
  let U : T := ⟨u, hu⟩
  let H := G.induce T
  let f : H ↪g G := induceEmbedding G T
  have ha := noOddCentres_of_embedding f hb
  have hc := noOddCentres_of_embedding (SimpleGraph.Embedding.complEquiv f) hbc
  have hh : ¬ ErdosHajnal.bullGraph ⊴ H := by rintro ⟨w⟩; exact hf ⟨f.comp w⟩
  rcases perfect_one_side spgt H U ha hc hh with h | h
  · left
    let P : Set V := ↑(BullReduction.pivotNeighbors G S u)
    have hm (x : P) : (x : V) ∈ S ∧ G.Adj u x := by
      have hx : (x : V) ∈ BullReduction.pivotNeighbors G S u := x.property
      exact Finset.mem_filter.mp (by simpa only [BullReduction.pivotNeighbors] using hx)
    let e : G.induce P ↪g H.induce (posSide H U) := {
      toFun := fun x => ⟨⟨x.val, (hm x).1⟩, (hm x).2⟩
      inj' := fun x y q => Subtype.ext (congrArg (fun v => v.val.val) q)
      map_rel_iff' := Iff.rfl
    }
    exact BullReduction.perfect_of_embedding e h
  · right
    let P : Set V := ↑(BullReduction.pivotNonneighbors G S u)
    have hm (x : P) : (x : V) ∈ S ∧ (x : V) ≠ u ∧ ¬ G.Adj u x := by
      have hx : (x : V) ∈ BullReduction.pivotNonneighbors G S u := x.property
      exact Finset.mem_filter.mp (by simpa only [BullReduction.pivotNonneighbors] using hx)
    have hside (x : P) : (⟨x.val, (hm x).1⟩ : T) ∈ negSide H U := by
      apply (H.compl_adj _ _).mpr
      exact ⟨fun q => (hm x).2.1 (congrArg Subtype.val q).symm, (hm x).2.2⟩
    let e : G.induce P ↪g H.induce (negSide H U) := {
      toFun := fun x => ⟨⟨x.val, (hm x).1⟩, hside x⟩
      inj' := fun x y q => Subtype.ext (congrArg (fun v => v.val.val) q)
      map_rel_iff' := Iff.rfl
    }
    exact BullReduction.perfect_of_embedding e h

/-- Assemble the final argument into its two named remaining interface calls,
not anonymous axioms. The external SPGT result is already available on site;
only the module-free-to-basic bridge remains part of this project. -/
theorem bull_narrow_from_module_free_basic
    (spgt : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      StrongPerfectGraph.Main.IsPerfect G ↔ StrongPerfectGraph.Main.IsBerge G)
    (basic : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (¬ ErdosHajnal.bullGraph ⊴ G) →
      (¬ ∃ X, BullReduction.NontrivialProperModule G X) →
        NoOddCentres G ∧ NoOddCentres Gᶜ)
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (hf : ¬ ErdosHajnal.bullGraph ⊴ G) : BullReduction.Narrow G := by
  apply BullReduction.bull_narrow_of_module_free _ G hf
  intro W _ H hx hmod
  exact narrow_of_basic spgt H (basic W H hx hmod).1 (basic W H hx hmod).2 hx

#print axioms narrow_of_basic
#print axioms bull_narrow_from_module_free_basic
end BullCounting



open SimpleGraph
open BullHoleNeighbors

namespace BullSplitModules

variable {V : Type} {G : SimpleGraph V} {S : Set V}

def Center (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  x ∉ S ∧ ∀ y ∈ S, G.Adj x y

def Anticenter (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  x ∉ S ∧ ∀ y ∈ S, ¬ G.Adj x y

def Mixed (G : SimpleGraph V) (S : Set V) (x : V) : Prop :=
  x ∉ S ∧ (∃ y ∈ S, G.Adj x y) ∧ (∃ y ∈ S, ¬ G.Adj x y)

def SplitSet (G : SimpleGraph V) (S : Set V) : Prop :=
  (∃ u ∈ S, ∃ v ∈ S, u ≠ v) ∧
  ∀ x, Mixed G S x → ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S,
    u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
    ((G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w ∧
       G.Adj x u ∧ G.Adj x v ∧ ¬ G.Adj x w) ∨
     (¬ G.Adj u v ∧ ¬ G.Adj v w ∧ G.Adj u w ∧
       G.Adj x u ∧ ¬ G.Adj x v ∧ ¬ G.Adj x w))

/-- The bull adjacency pattern itself implies all five vertices are distinct. -/
theorem bull_pattern {p q r s t : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s)
    (hqt : G.Adj q t) (hrt : G.Adj r t)
    (hpr : ¬ G.Adj p r) (hps : ¬ G.Adj p s) (hpt : ¬ G.Adj p t)
    (hqs : ¬ G.Adj q s) (hst : ¬ G.Adj s t) :
    ErdosHajnal.bullGraph ⊴ G := by
  have npr : p ≠ r := fun h => hpt (h ▸ hrt)
  have nps : p ≠ s := fun h => hqs (h ▸ hpq.symm)
  have npt : p ≠ t := fun h => hpr (h ▸ hrt.symm)
  have nqs : q ≠ s := fun h => hps (h ▸ hpq)
  have nst : s ≠ t := fun h => hqs (h ▸ hqt)
  have npq := G.ne_of_adj hpq
  have nqr := G.ne_of_adj hqr
  have nrs := G.ne_of_adj hrs
  have nqt := G.ne_of_adj hqt
  have nrt := G.ne_of_adj hrt
  apply bull_obstruction (a := p) (u := q) (y := r) (z := s) (x := t) _ hpq hqr hrs hqt hrt hpr hps hpt hqs hst
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero]

/-- Observation (1) of §3.1, with both orientations expressed at once. -/
theorem local_exclusion (hf : ¬ ErdosHajnal.bullGraph ⊴ G)
    (hs : SplitSet G S) {a c x : V}
    (ha : Anticenter G S a) (hc : Center G S c) (hx : Mixed G S x) :
    (G.Adj c a → G.Adj c x) ∧ (G.Adj x a → G.Adj c a) := by
  obtain ⟨u,hu,v,hv,w,hw,_,_,_,hp | hp⟩ := hs.2 x hx
  · obtain ⟨huv,hvw,huw,hxu,hxv,hxw⟩ := hp
    have hxa : ¬ G.Adj x a := by
      intro h
      exact hf (bull_pattern h.symm hxv hvw hxu huv.symm
        (ha.2 v hv) (ha.2 w hw) (ha.2 u hu) hxw (fun h => huw h.symm))
    refine ⟨?_, fun h => (hxa h).elim⟩
    intro hca
    by_contra hcx
    exact hf (bull_pattern hxv (hc.2 v hv).symm hca hvw (hc.2 w hw)
      (fun h => hcx h.symm) hxa hxw (fun h => ha.2 v hv h.symm) (ha.2 w hw))
  · obtain ⟨huv,hvw,huw,hxu,hxv,hxw⟩ := hp
    have hcx : G.Adj c x := by
      by_contra h
      exact hf (bull_pattern hxu (hc.2 u hu).symm (hc.2 v hv) huw (hc.2 w hw)
        (fun h' => h h'.symm) hxv hxw huv hvw)
    refine ⟨fun _ => hcx, ?_⟩
    intro hxa
    by_contra hca
    exact hf (bull_pattern hxa.symm hcx.symm (hc.2 v hv) hxu (hc.2 u hu)
      (fun h => hca h.symm) (ha.2 v hv) (ha.2 u hu) hxv (fun h => huv h.symm))

inductive Reach (G : SimpleGraph V) (S : Set V) : V → Prop
  | start {x} : Mixed G S x → Reach G S x
  | step {x y} : Reach G S x → Anticenter G S y → G.Adj x y → Reach G S y

lemma reach_outside {x : V} (hx : Reach G S x) : x ∉ S := by
  cases hx with
  | start h => exact h.1
  | step _ h _ => exact h.1

lemma reach_missing (hs : SplitSet G S) {x : V} (hx : Reach G S x) :
    ∃ s ∈ S, ¬ G.Adj x s := by
  cases hx with
  | start h => exact h.2.2
  | step _ h _ =>
    obtain ⟨s,hs',_,_,_⟩ := hs.1
    exact ⟨s,hs',h.2 s hs'⟩

/-- Strengthened reachability invariant: no reachable vertex has an edge to
an anticenter missing a given center. This avoids shortest path machinery. -/
theorem reach_invariant (hf : ¬ ErdosHajnal.bullGraph ⊴ G)
    (hs : SplitSet G S)
    (hor : ∀ c, Center G S c → ∃ a, Anticenter G S a ∧ G.Adj c a)
    {x : V} (hr : Reach G S x) :
    ∀ c, Center G S c → G.Adj c x ∧
      ∀ b, Anticenter G S b → ¬ G.Adj c b → ¬ G.Adj x b := by
  induction hr with
  | start hx =>
    intro c hc
    obtain ⟨a,ha,hca⟩ := hor c hc
    exact ⟨(local_exclusion hf hs ha hc hx).1 hca,
      fun b hb hcb hxb => hcb ((local_exclusion hf hs hb hc hx).2 hxb)⟩
  | @step x y hr hy hxy ih =>
    intro c hc
    obtain ⟨hcx,hbad⟩ := ih c hc
    have hcy : G.Adj c y := by
      by_contra hn
      exact hbad y hy hn hxy
    refine ⟨hcy,?_⟩
    intro b hb hcb hyb
    have hxb := hbad b hb hcb
    obtain ⟨s,hss,hsx⟩ := reach_missing hs hr
    exact hf (bull_pattern (hc.2 s hss).symm hcy hyb hcx hxy.symm
      (fun h => hy.2 s hss h.symm) (fun h => hb.2 s hss h.symm)
      (fun h => hsx h.symm) hcb (fun h => hxb h.symm))

theorem oriented_module (hf : ¬ ErdosHajnal.bullGraph ⊴ G)
    (hs : SplitSet G S) (hc : ∃ c, Center G S c)
    (hor : ∀ c, Center G S c → ∃ a, Anticenter G S a ∧ G.Adj c a) :
    ∃ Z, BullReduction.NontrivialProperModule G Z := by
  classical
  let Z : Set V := {v | v ∈ S ∨ Reach G S v}
  obtain ⟨u,hu,v,hv,huv⟩ := hs.1
  obtain ⟨c,hc⟩ := hc
  refine ⟨Z,?_,⟨u,Or.inl hu,v,Or.inl hv,huv⟩,⟨c,?_⟩⟩
  · intro z hz
    have hzs : z ∉ S := fun h => hz (Or.inl h)
    have hzr : ¬ Reach G S z := fun h => hz (Or.inr h)
    by_cases hcent : ∀ s ∈ S, G.Adj z s
    · left
      intro t ht
      rcases ht with ht | ht
      · exact hcent t ht
      · exact (reach_invariant hf hs hor ht z ⟨hzs,hcent⟩).1
    · right
      have hanti : ∀ s ∈ S, ¬ G.Adj z s := by
        intro s hss hzs'
        push Not at hcent
        exact hzr (Reach.start ⟨hzs,⟨s,hss,hzs'⟩,hcent⟩)
      intro t ht hzt
      rcases ht with ht | ht
      · exact hanti t ht hzt
      · exact hzr (Reach.step ht ⟨hzs,hanti⟩ hzt.symm)
  · intro h
    rcases h with h | h
    · exact hc.1 h
    · obtain ⟨s,hss,hmiss⟩ := reach_missing hs h
      exact hmiss (hc.2 s hss)

/-- The bull is self-complementary: this explicit embedding permutes its five vertices. -/
def bullToCompl : ErdosHajnal.bullGraph ↪g ErdosHajnal.bullGraphᶜ where
  toFun := ![2,0,3,1,4]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' := by
    intro i j
    change ErdosHajnal.bullGraphᶜ.Adj ((![2,0,3,1,4] : Fin 5 → Fin 5) i)
      ((![2,0,3,1,4] : Fin 5 → Fin 5) j) ↔ ErdosHajnal.bullGraph.Adj i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.compl_adj, ErdosHajnal.bullGraph, SimpleGraph.fromEdgeSet_adj]

theorem bullFree_compl (hf : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ¬ ErdosHajnal.bullGraph ⊴ Gᶜ := by
  rintro ⟨e⟩
  have ec : ErdosHajnal.bullGraphᶜ ↪g G := by
    simpa using (SimpleGraph.Embedding.complEquiv e)
  exact hf ⟨ec.comp bullToCompl⟩

lemma compl_adj_of_outside {x y : V} (hx : x ∉ S) (hy : y ∈ S) :
    Gᶜ.Adj x y ↔ ¬ G.Adj x y := by
  have hne : x ≠ y := fun h => hx (h.symm ▸ hy)
  simp [SimpleGraph.compl_adj,hne]

lemma center_compl {x : V} (hx : Anticenter G S x) : Center Gᶜ S x :=
  ⟨hx.1,fun y hy => (compl_adj_of_outside hx.1 hy).2 (hx.2 y hy)⟩

lemma anticenter_compl {x : V} (hx : Center G S x) : Anticenter Gᶜ S x :=
  ⟨hx.1,fun y hy h => (compl_adj_of_outside hx.1 hy).1 h (hx.2 y hy)⟩

lemma center_of_compl {x : V} (hx : Anticenter Gᶜ S x) : Center G S x := by
  simpa using (center_compl hx)

lemma anticenter_of_compl {x : V} (hx : Center Gᶜ S x) : Anticenter G S x := by
  simpa using (anticenter_compl hx)

lemma split_compl (hs : SplitSet G S) : SplitSet Gᶜ S := by
  classical
  refine ⟨hs.1,?_⟩
  intro x hx
  obtain ⟨s,hss,ha⟩ := hx.2.1
  obtain ⟨t,htt,hn⟩ := hx.2.2
  have hmix : Mixed G S x := ⟨hx.1,
    ⟨t,htt,by by_contra h; exact hn ((compl_adj_of_outside hx.1 htt).2 h)⟩,
    ⟨s,hss,(compl_adj_of_outside hx.1 hss).1 ha⟩⟩
  obtain ⟨u,hu,v,hv,w,hw,huv,hvw,huw,hp⟩ := hs.2 x hmix
  refine ⟨w,hw,v,hv,u,hu,hvw.symm,huv.symm,huw.symm,?_⟩
  have hwu : w ≠ u := huw.symm
  have hwv : w ≠ v := hvw.symm
  have hvu : v ≠ u := huv.symm
  rcases hp with hp | hp
  · right
    obtain ⟨a,b,c,d,e,f⟩ := hp
    exact ⟨fun h => (SimpleGraph.compl_adj _ _ _).1 h |>.2 b.symm,
      fun h => (SimpleGraph.compl_adj _ _ _).1 h |>.2 a.symm,
      (SimpleGraph.compl_adj _ _ _).2 ⟨hwu,fun h => c h.symm⟩,
      (compl_adj_of_outside hx.1 hw).2 f,
      fun h => (compl_adj_of_outside hx.1 hv).1 h e,
      fun h => (compl_adj_of_outside hx.1 hu).1 h d⟩
  · left
    obtain ⟨a,b,c,d,e,f⟩ := hp
    exact ⟨(SimpleGraph.compl_adj _ _ _).2 ⟨hwv,fun h => b h.symm⟩,
      (SimpleGraph.compl_adj _ _ _).2 ⟨hvu,fun h => a h.symm⟩,
      fun h => (SimpleGraph.compl_adj _ _ _).1 h |>.2 c.symm,
      (compl_adj_of_outside hx.1 hw).2 f,
      (compl_adj_of_outside hx.1 hv).2 e,
      fun h => (compl_adj_of_outside hx.1 hu).1 h d⟩

lemma module_of_compl {Z : Set V} (h : BullReduction.NontrivialProperModule Gᶜ Z) :
    BullReduction.NontrivialProperModule G Z := by
  classical
  refine ⟨?_,h.2⟩
  intro x hx
  rcases h.1 x hx with hc | ha
  · right
    intro y hy
    exact (compl_adj_of_outside hx hy).1 (hc y hy)
  · left
    intro y hy
    by_contra hn
    exact ha y hy ((compl_adj_of_outside hx hy).2 hn)

/-- Chudnovsky–Safra §3.1, without a finiteness assumption. -/
theorem split_module (hf : ¬ ErdosHajnal.bullGraph ⊴ G)
    (hs : SplitSet G S) (hc : ∃ c, Center G S c)
    (ha : ∃ a, Anticenter G S a) :
    ∃ Z, BullReduction.NontrivialProperModule G Z := by
  classical
  by_cases hor : ∀ c, Center G S c → ∃ a, Anticenter G S a ∧ G.Adj c a
  · exact oriented_module hf hs hc hor
  · push Not at hor
    obtain ⟨c,hc',hno⟩ := hor
    obtain ⟨a,ha'⟩ := ha
    obtain ⟨Z,hZ⟩ := oriented_module (bullFree_compl hf) (split_compl hs)
      ⟨a,center_compl ha'⟩ (by
        intro b hb
        have hba := anticenter_of_compl hb
        have hbc : b ≠ c := by
          intro h
          subst b
          obtain ⟨s,hs',_,_,_⟩ := hs.1
          exact hba.2 s hs' (hc'.2 s hs')
        exact ⟨c,anticenter_compl hc', (SimpleGraph.compl_adj _ _ _).2
          ⟨hbc,fun h => hno b hba h.symm⟩⟩)
    exact ⟨Z,module_of_compl hZ⟩

#print axioms bull_pattern
#print axioms local_exclusion
#print axioms reach_invariant
#print axioms oriented_module
#print axioms bullFree_compl
#print axioms split_compl
#print axioms split_module

end BullSplitModules



open SimpleGraph BullHoleNeighbors BullSplitModules
open scoped Fin.NatCast

namespace BullHoleSplit

/-- Nonempty proper selections on a cyclically ordered set have a boundary. -/
lemma mixed_boundary {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (hp : ∃ i, P i) (hm : ∃ i, ¬ P i) : ∃ i, P i ∧ ¬ P (i+1) := by
  classical
  by_contra! h
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hm
  have hall (k : ℕ) : P (i + (k : Fin n)) := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact h _ ih
  have hcast : ((j-i).val : Fin n) = j-i := Fin.cast_val_eq_self _
  have hreach := hall (j-i).val
  rw [hcast, add_comm i, sub_add_cancel] at hreach
  exact hj hreach

/-- Natural-index form of cyclic adjacency. -/
lemma adj_val {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n) (a b : Fin n) :
    G.Adj (C.vertex a) (C.vertex b) ↔
      b.val = a.val + 1 ∨ (a.val + 1 = n ∧ b.val = 0) ∨
      a.val = b.val + 1 ∨ (b.val + 1 = n ∧ a.val = 0) := by
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [C.adj_iff]
  simp only [Fin.ext_iff, Fin.val_add_eq_ite, hone]
  have ha := a.isLt
  have hb := b.isLt
  split <;> split <;> omega

def rotate {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (C : IndexedHole G n) (i : Fin n) : IndexedHole G n where
  vertex j := C.vertex (i+j)
  injective := fun _ _ h => add_left_cancel (C.injective h)
  adj_iff a b := by
    rw [C.adj_iff]
    simp only [add_assoc, add_right_inj]

/-- The vertex set of a hole of length ≥5 is a split set (paper §1.4).
No bull-free or oddness assumption is needed for this particular lemma. -/
theorem hole_split {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    (hn : 5 ≤ n) (C : IndexedHole G n) : SplitSet G (Set.range C.vertex) := by
  classical
  have h01 : G.Adj (C.vertex 0) (C.vertex 1) :=
    (C.adj_iff _ _).mpr (Or.inl (zero_add 1).symm)
  refine ⟨⟨C.vertex 0,⟨0,rfl⟩,C.vertex 1,⟨1,rfl⟩,G.ne_of_adj h01⟩,?_⟩
  intro x hx
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := hx.2.1
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := hx.2.2
  obtain ⟨i,hi,hi1⟩ := mixed_boundary (fun l => G.Adj x (C.vertex l)) ⟨j,hj⟩ ⟨k,hk⟩
  let D := rotate C i
  have memD (t : Fin n) : D.vertex t ∈ Set.range C.vertex := ⟨i+t,rfl⟩
  have hx0 : G.Adj x (D.vertex 0) := by simpa [D,rotate] using hi
  have hx1 : ¬ G.Adj x (D.vertex 1) := hi1
  let a : Fin n := ⟨n-1,by omega⟩
  let b : Fin n := ⟨n-2,by omega⟩
  have ha : a.val = n-1 := rfl
  have hb : b.val = n-2 := rfl
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have hzero : (0 : Fin n).val = 0 := rfl
  have da0 : G.Adj (D.vertex a) (D.vertex 0) := by
    rw [adj_val hn D,ha,hzero]; omega
  have d01 : G.Adj (D.vertex 0) (D.vertex 1) := by
    rw [adj_val hn D,hzero,hone]; omega
  have dba : G.Adj (D.vertex b) (D.vertex a) := by
    rw [adj_val hn D,hb,ha]; omega
  have na1 : ¬ G.Adj (D.vertex a) (D.vertex 1) := by
    rw [adj_val hn D,ha,hone]; omega
  have n0b : ¬ G.Adj (D.vertex 0) (D.vertex b) := by
    rw [adj_val hn D,hzero,hb]; omega
  have nb1 : ¬ G.Adj (D.vertex b) (D.vertex 1) := by
    rw [adj_val hn D,hb,hone]; omega
  have nea1 : D.vertex a ≠ D.vertex 1 := by
    intro h
    have h' := congrArg Fin.val (D.injective h)
    rw [ha,hone] at h'; omega
  have ne0b : D.vertex 0 ≠ D.vertex b := by
    intro h
    have h' := congrArg Fin.val (D.injective h)
    rw [hzero,hb] at h'; omega
  have neb1 : D.vertex b ≠ D.vertex 1 := by
    intro h
    have h' := congrArg Fin.val (D.injective h)
    rw [hb,hone] at h'; omega
  by_cases hxa : G.Adj x (D.vertex a)
  · exact ⟨D.vertex a,memD a,D.vertex 0,memD 0,D.vertex 1,memD 1,
      G.ne_of_adj da0,G.ne_of_adj d01,nea1,Or.inl ⟨da0,d01,na1,hxa,hx0,hx1⟩⟩
  · by_cases hxb : G.Adj x (D.vertex b)
    · exact ⟨D.vertex b,memD b,D.vertex 1,memD 1,D.vertex a,memD a,
        neb1,nea1.symm,G.ne_of_adj dba,Or.inr ⟨nb1,fun h => na1 h.symm,dba,hxb,hx1,hxa⟩⟩
    · exact ⟨D.vertex 0,memD 0,D.vertex b,memD b,D.vertex 1,memD 1,
        ne0b,neb1,G.ne_of_adj d01,Or.inr ⟨n0b,nb1,d01,hx0,hxb,hx1⟩⟩


#print axioms hole_split
end BullHoleSplit



/-- The locally used narrowness predicate unfolds to the exact platform target. -/
theorem bull_narrow_target_shape {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : BullReduction.Narrow G) :
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∀ s : Finset V,
        (∀ t : Set (↑s : Set V),
          ((G.induce (↑s : Set V)).induce t).Colorable
            ((G.induce (↑s : Set V)).induce t).cliqueNum) →
        ∑ v ∈ s, w v ≤ 1) →
      ∑ v : V, (w v)^2 ≤ 1 := h

#print axioms bull_narrow_target_shape

namespace BullCounting

/-- Turn the exact §3.1 API into the definition consumed by §4.
The sole graph-structural input still supplied here is the odd-hole split lemma. -/
theorem basic_of_holeSplit
    (holeSplit : ∀ {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n],
      5 ≤ n → n % 2 = 1 → ∀ C : IndexedHole G n,
        BullSplitModules.SplitSet G (Set.range C.vertex))
    {V : Type} {G : SimpleGraph V}
    (hf : ¬ ErdosHajnal.bullGraph ⊴ G)
    (hmod : ¬ ∃ X, BullReduction.NontrivialProperModule G X) :
    NoOddCentres G ∧ NoOddCentres Gᶜ := by
  have one {H : SimpleGraph V} (hH : ¬ ErdosHajnal.bullGraph ⊴ H)
      (hm : ¬ ∃ X, BullReduction.NontrivialProperModule H X) : NoOddCentres H := by
    intro n _ C hn ho c a hc ha
    apply hm
    apply BullSplitModules.split_module hH (holeSplit hn ho C)
    · refine ⟨c, ?_, ?_⟩
      · rintro ⟨i,rfl⟩
        exact H.irrefl (hc i)
      · rintro _ ⟨i,rfl⟩
        exact hc i
    · refine ⟨a, ?_, ?_⟩
      · rintro ⟨i,rfl⟩
        exact ha (i+1) ((C.adj_iff i (i+1)).mpr (Or.inl rfl))
      · rintro _ ⟨i,rfl⟩
        exact ha i
  exact ⟨one hf hmod, one (bullFree_compl hf) (fun ⟨X,hX⟩ =>
    hmod ⟨X,BullSplitModules.module_of_compl hX⟩)⟩

/-- Exact target type, factored over the existing SPGT and the hole-split lemma. -/
theorem bull_narrow_checked_interface
    (spgt : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      StrongPerfectGraph.Main.IsPerfect G ↔ StrongPerfectGraph.Main.IsBerge G)
    (holeSplit : ∀ {V : Type} {G : SimpleGraph V} {n : ℕ} [NeZero n],
      5 ≤ n → n % 2 = 1 → ∀ C : IndexedHole G n,
        BullSplitModules.SplitSet G (Set.range C.vertex))
    {V : Type} [Fintype V] (G : SimpleGraph V) (hf : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∀ s : Finset V,
        (∀ t : Set (↑s : Set V),
          ((G.induce (↑s : Set V)).induce t).Colorable
            ((G.induce (↑s : Set V)).induce t).cliqueNum) →
        ∑ v ∈ s, w v ≤ 1) →
      ∑ v : V, (w v)^2 ≤ 1 := by
  exact bull_narrow_target_shape G
    (bull_narrow_from_module_free_basic spgt
      (fun W _ H hH hM => basic_of_holeSplit holeSplit hH hM) G hf)

#print axioms basic_of_holeSplit
#print axioms bull_narrow_checked_interface

end BullCounting

theorem solution {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : ¬ ErdosHajnal.bullGraph ⊴ G) :
    ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      (∀ s : Finset V,
        (∀ t : Set (↑s : Set V),
          ((G.induce (↑s : Set V)).induce t).Colorable
            ((G.induce (↑s : Set V)).induce t).cliqueNum) →
        ∑ v ∈ s, w v ≤ 1) →
      ∑ v : V, (w v)^2 ≤ 1 := by
  apply BullCounting.bull_narrow_checked_interface _ _ G hfree
  · intro W _ _ H
    exact StrongPerfectGraph.Main.perfect_iff_berge H
  · intro W H n nz hn _ C
    exact BullHoleSplit.hole_split hn C

#print axioms solution

