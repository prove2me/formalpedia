-- Prove2me | solution 1 for AgnosticTNS.Aux.MT2.line_graph_td_of_contraction_seq_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:20.039539+00:00
-- url     : https://prove2.me/submissions/0a10b592-bcba-42ab-ab4d-ebef854a6c08

import Mathlib
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
open Classical
open AgnosticTNS.Supplement
namespace AgnosticTNS.Aux.MT2pf
open AgnosticTNS
variable {n : ℕ}

def mergeP (P : Finset (Finset (Fin n))) (s : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (s.1 ∪ s.2) ((P.erase s.1).erase s.2)

lemma contrParts_take_succ (steps : List (Finset (Fin n) × Finset (Fin n))) (k : ℕ)
    (hk : k < steps.length) :
    contrParts (steps.take (k+1)) = mergeP (contrParts (steps.take k)) steps[k] := by
  unfold contrParts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

structure IsPart (P : Finset (Finset (Fin n))) : Prop where
  ne : ∀ X ∈ P, X.Nonempty
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ v, ∃ X ∈ P, v ∈ X

lemma isPart_init : IsPart (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX; simp only [Finset.mem_image] at hX; obtain ⟨v, _, rfl⟩ := hX; simp
  · intro X hX Y hY hXY
    simp only [Finset.mem_image] at hX hY
    obtain ⟨v, _, rfl⟩ := hX; obtain ⟨w, _, rfl⟩ := hY
    simp only [Finset.disjoint_singleton]
    intro h; exact hXY (by rw [h])
  · intro v; exact ⟨{v}, by simp, by simp⟩

lemma card_init : (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma eq_of_mem_inter {P : Finset (Finset (Fin n))} (hP : IsPart P) {X Y : Finset (Fin n)}
    (hX : X ∈ P) (hY : Y ∈ P) (h : (X ∩ Y).Nonempty) : X = Y := by
  by_contra hne
  have := hP.disj X hX Y hY hne
  rw [Finset.disjoint_iff_inter_eq_empty] at this
  rw [this] at h; simp at h

lemma isPart_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : IsPart (mergeP P (A, B)) := by
  unfold mergeP
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne X hX
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    have key : ∀ Z, Z ≠ B → Z ≠ A → Z ∈ P → Disjoint (A ∪ B) Z := by
      intro Z h1 h2 hZ
      rw [Finset.disjoint_union_left]
      exact ⟨hP.disj A hA Z hZ (Ne.symm h2), hP.disj B hB Z hZ (Ne.symm h1)⟩
    rcases hX with rfl | ⟨hX1, hX2, hX⟩ <;> rcases hY with rfl | ⟨hY1, hY2, hY⟩
    · exact absurd rfl hXY
    · exact key Y hY1 hY2 hY
    · exact (key X hX1 hX2 hX).symm
    · exact hP.disj X hX Y hY hXY
  · intro v
    obtain ⟨X, hX, hv⟩ := hP.cover v
    by_cases h1 : X = A
    · subst h1; exact ⟨X ∪ B, by simp, Finset.mem_union_left _ hv⟩
    by_cases h2 : X = B
    · subst h2; exact ⟨A ∪ X, by simp, Finset.mem_union_right _ hv⟩
    exact ⟨X, by simp [h1, h2, hX], hv⟩

lemma card_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : (mergeP P (A, B)).card + 1 = P.card := by
  unfold mergeP
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    simp only [Finset.mem_erase] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := eq_of_mem_inter hP h3 hA (by
      obtain ⟨a, ha⟩ := hP.ne A hA
      exact ⟨a, Finset.mem_inter.2 ⟨Finset.mem_union_left _ ha, ha⟩⟩)
    have hBsub : B ⊆ A := this ▸ Finset.subset_union_right
    obtain ⟨b, hb⟩ := hP.ne B hB
    exact hAB (eq_of_mem_inter hP hA hB ⟨b, Finset.mem_inter.2 ⟨hBsub hb, hb⟩⟩)
  rw [Finset.card_insert_of_notMem hnot]
  have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  rw [Finset.card_erase_of_mem hBA, Finset.card_erase_of_mem hA]
  have : 2 ≤ P.card := by
    have : ({A, B} : Finset _) ⊆ P := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hAB] at this; exact this
  omega

/-- one-step coarsening -/
lemma coarse_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {X Y : Finset (Fin n)} (hX : X ∈ mergeP P (A, B)) (hY : Y ∈ P)
    (h : (X ∩ Y).Nonempty) : Y ⊆ X := by
  unfold mergeP at hX
  simp only [Finset.mem_insert, Finset.mem_erase] at hX
  rcases hX with rfl | ⟨_, _, hX⟩
  · obtain ⟨v, hv⟩ := h
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv with ⟨hvA | hvB, hvY⟩
    · rw [← eq_of_mem_inter hP hA hY ⟨v, Finset.mem_inter.2 ⟨hvA, hvY⟩⟩]
      exact Finset.subset_union_left
    · rw [← eq_of_mem_inter hP hB hY ⟨v, Finset.mem_inter.2 ⟨hvB, hvY⟩⟩]
      exact Finset.subset_union_right
  · rw [eq_of_mem_inter hP hX hY h]


section Seq
variable (steps : List (Finset (Fin n) × Finset (Fin n)))

def PP (k : ℕ) : Finset (Finset (Fin n)) := contrParts (steps.take k)
def sA (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).1
def sB (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).2
def sS (k : ℕ) : Finset (Fin n) := sA steps k ∪ sB steps k

def Valid : Prop := ∀ (k : ℕ) (hk : k < steps.length),
  steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
    steps[k].1 ≠ steps[k].2

variable {steps}

lemma getD_eq {k : ℕ} (hk : k < steps.length) : steps.getD k (∅, ∅) = steps[k] :=
  List.getD_eq_getElem _ _ hk

lemma PP_succ {k : ℕ} (hk : k < steps.length) :
    PP steps (k+1) = mergeP (PP steps k) (sA steps k, sB steps k) := by
  unfold PP sA sB; rw [contrParts_take_succ _ _ hk, getD_eq hk]

lemma valid_k (hv : Valid steps) {k : ℕ} (hk : k < steps.length) :
    sA steps k ∈ PP steps k ∧ sB steps k ∈ PP steps k ∧ sA steps k ≠ sB steps k := by
  unfold sA sB PP; rw [getD_eq hk]; exact hv k hk

lemma PP_zero : PP steps 0 = Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by
  simp [PP, contrParts]

theorem inv (hv : Valid steps) : ∀ k ≤ steps.length, IsPart (PP steps k) ∧ (PP steps k).card + k = n := by
  intro k
  induction k with
  | zero => intro _; rw [PP_zero]; exact ⟨isPart_init, by rw [card_init, Nat.add_zero]⟩
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    obtain ⟨hP, hc⟩ := ih (by omega)
    obtain ⟨hA, hB, hAB⟩ := valid_k hv hk'
    rw [PP_succ hk']
    refine ⟨isPart_merge hP hA hB hAB, ?_⟩
    have := card_merge hP hA hB hAB; omega

lemma coarse (hv : Valid steps) {j : ℕ} : ∀ (t : ℕ), j + t ≤ steps.length →
    ∀ {X Y : Finset (Fin n)}, X ∈ PP steps (j + t) → Y ∈ PP steps j → (X ∩ Y).Nonempty → Y ⊆ X := by
  intro t
  induction t with
  | zero =>
    intro hk X Y hX hY h
    rw [eq_of_mem_inter (inv hv j (by omega)).1 hX hY h]
  | succ t ih =>
    intro hk X Y hX hY h
    have hk' : j + t < steps.length := by omega
    obtain ⟨v, hv'⟩ := h
    rw [Finset.mem_inter] at hv'
    obtain ⟨Z, hZ, hvZ⟩ := (inv hv (j+t) (by omega)).1.cover v
    have h1 := ih (by omega) hZ hY ⟨v, Finset.mem_inter.2 ⟨hvZ, hv'.2⟩⟩
    obtain ⟨hA, hB, _⟩ := valid_k hv hk'
    rw [show j + (t+1) = (j+t) + 1 by omega, PP_succ hk'] at hX
    have h2 := coarse_merge (inv hv (j+t) (by omega)).1 hA hB hX hZ ⟨v, Finset.mem_inter.2 ⟨hv'.1, hvZ⟩⟩
    exact h1.trans h2

lemma coarse' (hv : Valid steps) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps.length)
    {X Y : Finset (Fin n)} (hX : X ∈ PP steps k) (hY : Y ∈ PP steps j) (h : (X ∩ Y).Nonempty) :
    Y ⊆ X := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact coarse hv t hk hX hY h

lemma sS_mem (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : sS steps k ∈ PP steps (k+1) := by
  rw [PP_succ hk]; simp [mergeP, sS]

lemma sS_card (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : 2 ≤ (sS steps k).card := by
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  unfold sS
  rw [Finset.card_union_of_disjoint (hP.disj _ hA _ hB hAB)]
  have := (hP.ne _ hA).card_pos; have := (hP.ne _ hB).card_pos; omega

lemma origin (hv : Valid steps) : ∀ k ≤ steps.length, ∀ X ∈ PP steps k,
    X.card = 1 ∨ ∃ j < k, sS steps j = X := by
  intro k
  induction k with
  | zero =>
    intro _ X hX; rw [PP_zero] at hX; simp only [Finset.mem_image] at hX
    obtain ⟨v, _, rfl⟩ := hX; left; simp
  | succ k ih =>
    intro hk X hX
    have hk' : k < steps.length := by omega
    rw [PP_succ hk'] at hX
    unfold mergeP at hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · right; exact ⟨k, by omega, rfl⟩
    · rcases ih (by omega) X hX with h | ⟨j, hj, h⟩
      · left; exact h
      · right; exact ⟨j, by omega, h⟩

end Seq

lemma le_foldr_max : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max l x hx).trans (le_max_right _ _)

/-! ## edge cuts as sets of `Sym2` -/

noncomputable def cs (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  G.edgeFinset.filter fun e => ∃ u ∈ X, ∃ v ∉ X, e = s(u, v)

lemma card_cut_eq (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (cut G X).card = (cs G X).card := by
  have : cs G X = (cut G X).map (Function.Embedding.subtype _) := by
    ext e
    rw [Finset.mem_map]
    constructor
    · intro h
      obtain ⟨he, hh⟩ := Finset.mem_filter.1 h
      refine ⟨⟨e, SimpleGraph.mem_edgeFinset.1 he⟩, ?_, rfl⟩
      unfold cut
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hh⟩
    · rintro ⟨⟨e', he'⟩, h, rfl⟩
      unfold cut at h
      obtain ⟨-, hh⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 he', hh⟩
  rw [this, Finset.card_map]

lemma mem_cs_of (G : SimpleGraph (Fin n)) {X : Finset (Fin n)} {u v : Fin n} (h : G.Adj u v)
    (hu : u ∈ X) (hv : v ∉ X) : s(u, v) ∈ cs G X :=
  Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 h, u, hu, v, hv, rfl⟩

lemma touch_of_cs {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ cs G X) : ∃ v ∈ X, v ∈ e := by
  obtain ⟨-, u, hu, v, -, rfl⟩ := Finset.mem_filter.1 h
  exact ⟨u, hu, Sym2.mem_mk_left u v⟩

lemma edge_of_cs {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {e : Sym2 (Fin n)}
    (h : e ∈ cs G X) : e ∈ G.edgeFinset := (Finset.mem_filter.1 h).1

/-- an edge touching a singleton `{v}` lies in its cut -/
lemma cs_single {G : SimpleGraph (Fin n)} {v : Fin n} {e : Sym2 (Fin n)}
    (he : e ∈ G.edgeFinset) (hv : v ∈ e) : e ∈ cs G {v} := by
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hv
  have hadj : G.Adj v y := SimpleGraph.mem_edgeFinset.1 he
  exact mem_cs_of G hadj (Finset.mem_singleton_self v)
    (by rw [Finset.mem_singleton]; exact fun h => hadj.ne h.symm)

lemma cs_two {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {e : Sym2 (Fin n)} (he : e ∈ G.edgeFinset) {a b : Fin n} (ha : a ∈ A) (hae : a ∈ e)
    (hb : b ∈ B) (hbe : b ∈ e) : e ∈ cs G A := by
  have hne : a ≠ b := fun h => Finset.disjoint_left.1 hAB ha (h ▸ hb)
  have : e = s(a, b) := (Sym2.mem_and_mem_iff hne).1 ⟨hae, hbe⟩
  subst this
  exact mem_cs_of G (SimpleGraph.mem_edgeFinset.1 he) ha (Finset.disjoint_left.1 hAB.symm hb)

lemma touch_cs {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    {e : Sym2 (Fin n)} (ht : ∃ v ∈ A, v ∈ e) (h : e ∈ cs G A ∪ cs G B) : e ∈ cs G A := by
  rcases Finset.mem_union.1 h with h | h
  · exact h
  · obtain ⟨a, ha, hae⟩ := ht
    obtain ⟨he, u, hu, x, hx, rfl⟩ := Finset.mem_filter.1 h
    exact cs_two hAB he ha hae hu (Sym2.mem_mk_left u x)

lemma card_union_cs (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (C : ℕ) (hAB : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hcA : 2 ≤ A.card → (cs G A).card ≤ C) (hcB : 2 ≤ B.card → (cs G B).card ≤ C)
    (hU : (cs G (A ∪ B)).card ≤ C) : (cs G A ∪ cs G B).card ≤ max (2 * C) 1 := by
  let E := (cs G A).filter fun e => ∃ a ∈ A, ∃ b ∈ B, e = s(a, b)
  have hsub : cs G A ∪ cs G B ⊆ cs G (A ∪ B) ∪ E := by
    intro e he
    rcases Finset.mem_union.1 he with h | h
    · obtain ⟨hE, u, hu, x, hx, rfl⟩ := Finset.mem_filter.1 h
      by_cases hxB : x ∈ B
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h, u, hu, x, hxB, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hE, u, Finset.mem_union_left _ hu, x,
          by simp [hx, hxB], rfl⟩)
    · obtain ⟨hE, u, hu, x, hx, rfl⟩ := Finset.mem_filter.1 h
      by_cases hxA : x ∈ A
      · have h1 : s(u, x) ∈ cs G A := cs_two hAB hE hxA (Sym2.mem_mk_right u x) hu
          (Sym2.mem_mk_left u x)
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h1, x, hxA, u, hu, Sym2.eq_swap⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hE, u, Finset.mem_union_right _ hu, x,
          by simp [hx, hxA], rfl⟩)
  have hE : E.card ≤ C ∨ E.card ≤ 1 := by
    by_cases h2A : 2 ≤ A.card
    · exact Or.inl ((Finset.card_le_card (Finset.filter_subset _ _)).trans (hcA h2A))
    by_cases h2B : 2 ≤ B.card
    · have : E ⊆ cs G B := by
        intro e he
        obtain ⟨h1, a, ha, b, hb, rfl⟩ := Finset.mem_filter.1 he
        exact Finset.mem_filter.2 ⟨edge_of_cs h1, b, hb, a,
          Finset.disjoint_left.1 hAB ha, Sym2.eq_swap⟩
      exact Or.inl ((Finset.card_le_card this).trans (hcB h2B))
    have h1A : A.card = 1 := by have := hA.card_pos; omega
    have h1B : B.card = 1 := by have := hB.card_pos; omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1A
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1B
    have : E ⊆ {s(u, v)} := by
      intro e he
      obtain ⟨-, a, ha, b, hb, rfl⟩ := Finset.mem_filter.1 he
      rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact Finset.mem_singleton_self _
    exact Or.inr ((Finset.card_le_card this).trans (by simp))
  have h1 : (cs G A ∪ cs G B).card ≤ (cs G (A ∪ B)).card + E.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rcases hE with h | h
  · exact le_trans (by omega : (cs G A ∪ cs G B).card ≤ 2 * C) (le_max_left _ _)
  · by_cases hC : C = 0
    · subst hC; exact le_trans (by omega : (cs G A ∪ cs G B).card ≤ 1) (le_max_right _ _)
    · exact le_trans (by omega : (cs G A ∪ cs G B).card ≤ 2 * C) (le_max_left _ _)

/-! ## trees -/

lemma isTree_join {V W : Type} [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (v : V) (w : W) :
    (G.sum H ⊔ SimpleGraph.edge (Sum.inl v) (Sum.inr w)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card] at hG hH ⊢
  refine ⟨hG.1.sum_sup_edge hH.1, ?_⟩
  have hne : (Sum.inl v : V ⊕ W) ≠ Sum.inr w := Sum.inl_ne_inr
  rw [SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne hne, Set.union_singleton,
    Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by
      rw [SimpleGraph.mem_edgeSet]; exact SimpleGraph.not_adj_sum_inl_inr v w) (Set.toFinite _),
    ← Nat.card_coe_set_eq, Nat.card_congr SimpleGraph.edgeSetSumEquiv, Nat.card_sum, Nat.card_sum]
  omega

lemma isTree_unit : (⊥ : SimpleGraph Unit).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, by simp⟩
  rw [SimpleGraph.connected_iff]
  exact ⟨fun a b => by cases a; cases b; rfl, ⟨()⟩⟩

/-! ## walk-connected node sets -/

def WC {ι : Type} (T : SimpleGraph ι) (S : Set ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∃ p : T.Walk i j, ∀ x ∈ p.support, x ∈ S

lemma lift_walk {ι : Type} {T : SimpleGraph ι} {S : Set ι} : ∀ {a b : ι} (p : T.Walk a b)
    (h : ∀ x ∈ p.support, x ∈ S),
    (T.induce S).Reachable ⟨a, h a p.start_mem_support⟩ ⟨b, h b p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Reachable.refl _
  | a, b, .cons (v := c) hadj q, h => by
    have hq : ∀ x ∈ q.support, x ∈ S := fun x hx => h x (by simp [hx])
    have hr := lift_walk q hq
    refine SimpleGraph.Reachable.trans ?_ hr
    exact SimpleGraph.Adj.reachable (show T.Adj a c from hadj)

lemma connected_of_WC {ι : Type} {T : SimpleGraph ι} {S : Set ι} (hne : S.Nonempty)
    (h : WC T S) : (T.induce S).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨p, hp⟩ := h i hi j hj
    exact lift_walk p hp
  · obtain ⟨i, hi⟩ := hne; exact ⟨⟨i, hi⟩⟩

lemma WC_of_hub {ι : Type} {T : SimpleGraph ι} {S : Set ι} (c : ι)
    (hS : ∀ i ∈ S, ∃ p : T.Walk i c, ∀ x ∈ p.support, x ∈ S) : WC T S := by
  intro i hi j hj
  obtain ⟨p, hp⟩ := hS i hi
  obtain ⟨q, hq⟩ := hS j hj
  refine ⟨p.append q.reverse, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x hx

lemma map_support {ι κ : Type} {T : SimpleGraph ι} {K : SimpleGraph κ} (f : T →g K)
    {a b : ι} (p : T.Walk a b) {S' : Set κ} (h : ∀ y ∈ p.support, f y ∈ S') :
    ∀ x ∈ (p.map f).support, x ∈ S' := by
  intro x hx
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy


lemma concat_support_mem {ι : Type} {T : SimpleGraph ι} {S : Set ι} {a b c : ι} (p : T.Walk a b)
    (h : T.Adj b c) (hp : ∀ x ∈ p.support, x ∈ S) (hc : c ∈ S) :
    ∀ x ∈ (p.concat h).support, x ∈ S := by
  intro x hx
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hp x hx
  · exact hc

/-! ## rooted tree decompositions of the edges touching a part -/

structure RTD (G : SimpleGraph (Fin n)) (C : ℕ) (X : Finset (Fin n)) where
  ι : Type
  fi : Fintype ι
  T : SimpleGraph ι
  B : ι → Finset (Sym2 (Fin n))
  r : ι
  tree : T.IsTree
  sub : ∀ i, B i ⊆ G.edgeFinset
  only : ∀ i, ∀ e ∈ B i, ∃ v ∈ X, v ∈ e
  cover : ∀ e ∈ G.edgeFinset, (∃ v ∈ X, v ∈ e) → ∃ i, e ∈ B i
  adj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v ∈ X, v ∈ e₁ ∧ v ∈ e₂) →
    ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i
  conn : ∀ e ∈ G.edgeFinset, (∃ v ∈ X, v ∈ e) → WC T {i | e ∈ B i}
  root : cs G X ⊆ B r
  size : ∀ i, (B i).card ≤ max (2 * C) 1 ∨ (i = r ∧ X.card = 1)

lemma RTD.single_sub {G : SimpleGraph (Fin n)} {C : ℕ} {X : Finset (Fin n)} (D : RTD G C X)
    (hX : X.card = 1) (i : D.ι) : D.B i ⊆ cs G X := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hX
  intro e he
  obtain ⟨w, hw, hwe⟩ := D.only i e he
  rw [Finset.mem_singleton] at hw; subst hw
  exact cs_single (D.sub i he) hwe

noncomputable def leaf (G : SimpleGraph (Fin n)) (C : ℕ) (v : Fin n) : RTD G C {v} where
  ι := Unit
  fi := inferInstance
  T := ⊥
  B := fun _ => cs G {v}
  r := ()
  tree := isTree_unit
  sub := fun _ => Finset.filter_subset _ _
  only := fun _ e he => touch_of_cs he
  cover := fun e he ⟨w, hw, hwe⟩ => by
    rw [Finset.mem_singleton] at hw; subst hw; exact ⟨(), cs_single he hwe⟩
  adj := fun e₁ he₁ e₂ he₂ ⟨w, hw, h1, h2⟩ => by
    rw [Finset.mem_singleton] at hw; subst hw; exact ⟨(), cs_single he₁ h1, cs_single he₂ h2⟩
  conn := fun e _ _ => by
    intro i hi j _
    cases i; cases j
    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; subst hx; exact hi⟩
  root := subset_refl _
  size := fun _ => Or.inr ⟨rfl, Finset.card_singleton v⟩

section Merge
variable {G : SimpleGraph (Fin n)} {C : ℕ} {A B : Finset (Fin n)}

/-- the joined tree: `(T₁ ⊕ root) ⊕ T₂` -/
def K1 (D₁ : RTD G C A) : SimpleGraph (D₁.ι ⊕ Unit) :=
  D₁.T.sum (⊥ : SimpleGraph Unit) ⊔ SimpleGraph.edge (Sum.inl D₁.r) (Sum.inr ())

def KK (D₁ : RTD G C A) (D₂ : RTD G C B) : SimpleGraph ((D₁.ι ⊕ Unit) ⊕ D₂.ι) :=
  (K1 D₁).sum D₂.T ⊔ SimpleGraph.edge (Sum.inl (Sum.inr ())) (Sum.inr D₂.r)

def f1 (D₁ : RTD G C A) (D₂ : RTD G C B) : D₁.T →g KK D₁ D₂ :=
  (SimpleGraph.Hom.ofLE le_sup_left).comp ((SimpleGraph.Embedding.sumInl).toHom.comp
    ((SimpleGraph.Hom.ofLE le_sup_left).comp (SimpleGraph.Embedding.sumInl).toHom))

def f2 (D₁ : RTD G C A) (D₂ : RTD G C B) : D₂.T →g KK D₁ D₂ :=
  (SimpleGraph.Hom.ofLE le_sup_left).comp (SimpleGraph.Embedding.sumInr).toHom

lemma f1_apply (D₁ : RTD G C A) (D₂ : RTD G C B) (a : D₁.ι) :
    f1 D₁ D₂ a = Sum.inl (Sum.inl a) := rfl

lemma f2_apply (D₁ : RTD G C A) (D₂ : RTD G C B) (b : D₂.ι) :
    f2 D₁ D₂ b = Sum.inr b := rfl

lemma adj_r1 (D₁ : RTD G C A) (D₂ : RTD G C B) :
    (KK D₁ D₂).Adj (Sum.inl (Sum.inl D₁.r)) (Sum.inl (Sum.inr ())) := by
  apply SimpleGraph.Hom.ofLE le_sup_left |>.map_adj
  show (K1 D₁).Adj (Sum.inl D₁.r) (Sum.inr ())
  apply SimpleGraph.Hom.ofLE le_sup_right |>.map_adj
  rw [SimpleGraph.edge_adj]; simp

lemma adj_r2 (D₁ : RTD G C A) (D₂ : RTD G C B) :
    (KK D₁ D₂).Adj (Sum.inr D₂.r) (Sum.inl (Sum.inr ())) := by
  apply SimpleGraph.Hom.ofLE le_sup_right |>.map_adj
  rw [SimpleGraph.edge_adj]; simp

noncomputable def mergeR (D₁ : RTD G C A) (D₂ : RTD G C B) (hAB : Disjoint A B)
    (hR : (cs G A ∪ cs G B).card ≤ max (2 * C) 1) : RTD G C (A ∪ B) where
  ι := (D₁.ι ⊕ Unit) ⊕ D₂.ι
  fi := by haveI := D₁.fi; haveI := D₂.fi; infer_instance
  T := KK D₁ D₂
  B := Sum.elim (Sum.elim D₁.B fun _ => cs G A ∪ cs G B) D₂.B
  r := Sum.inl (Sum.inr ())
  tree := by
    have := D₁.fi; have := D₂.fi
    exact isTree_join (isTree_join D₁.tree isTree_unit _ _) D₂.tree _ _
  sub := by
    rintro ((a | _) | b)
    · exact D₁.sub a
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    · exact D₂.sub b
  only := by
    rintro ((a | _) | b) e he
    · obtain ⟨v, hv, hve⟩ := D₁.only a e he; exact ⟨v, Finset.mem_union_left _ hv, hve⟩
    · rcases Finset.mem_union.1 he with h | h
      · obtain ⟨v, hv, hve⟩ := touch_of_cs h; exact ⟨v, Finset.mem_union_left _ hv, hve⟩
      · obtain ⟨v, hv, hve⟩ := touch_of_cs h; exact ⟨v, Finset.mem_union_right _ hv, hve⟩
    · obtain ⟨v, hv, hve⟩ := D₂.only b e he; exact ⟨v, Finset.mem_union_right _ hv, hve⟩
  cover := by
    intro e he ⟨v, hv, hve⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨i, hi⟩ := D₁.cover e he ⟨v, hv, hve⟩; exact ⟨Sum.inl (Sum.inl i), hi⟩
    · obtain ⟨i, hi⟩ := D₂.cover e he ⟨v, hv, hve⟩; exact ⟨Sum.inr i, hi⟩
  adj := by
    intro e₁ he₁ e₂ he₂ ⟨v, hv, h1, h2⟩
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨i, hi⟩ := D₁.adj e₁ he₁ e₂ he₂ ⟨v, hv, h1, h2⟩; exact ⟨Sum.inl (Sum.inl i), hi⟩
    · obtain ⟨i, hi⟩ := D₂.adj e₁ he₁ e₂ he₂ ⟨v, hv, h1, h2⟩; exact ⟨Sum.inr i, hi⟩
  conn := by
    intro e he ht
    by_cases hR' : e ∈ cs G A ∪ cs G B
    · -- hub at the new root
      apply WC_of_hub (Sum.inl (Sum.inr ()))
      rintro ((a | u) | b) hx
      · have hea : e ∈ D₁.B a := hx
        have hA' : e ∈ cs G A := touch_cs hAB (D₁.only a e hea) hR'
        have hr1 : e ∈ D₁.B D₁.r := D₁.root hA'
        obtain ⟨p, hp⟩ := D₁.conn e he (touch_of_cs hA') a hea D₁.r hr1
        exact ⟨(p.map (f1 D₁ D₂)).concat (adj_r1 D₁ D₂),
          concat_support_mem _ _ (map_support _ p (fun y hy => hp y hy)) hR'⟩
      · cases u
        exact ⟨SimpleGraph.Walk.nil, fun x hx' => by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx'; subst hx'; exact hR'⟩
      · have heb : e ∈ D₂.B b := hx
        have hB' : e ∈ cs G B := touch_cs hAB.symm (D₂.only b e heb) (by
          rw [Finset.union_comm]; exact hR')
        have hr2 : e ∈ D₂.B D₂.r := D₂.root hB'
        obtain ⟨p, hp⟩ := D₂.conn e he (touch_of_cs hB') b heb D₂.r hr2
        exact ⟨(p.map (f2 D₁ D₂)).concat (adj_r2 D₁ D₂),
          concat_support_mem _ _ (map_support _ p (fun y hy => hp y hy)) hR'⟩
    · obtain ⟨v, hv, hve⟩ := ht
      rcases Finset.mem_union.1 hv with hvA | hvB
      · -- everything lies in the first tree
        have hnot : ∀ b, e ∉ D₂.B b := fun b heb => by
          obtain ⟨w, hw, hwe⟩ := D₂.only b e heb
          exact hR' (Finset.mem_union_left _ (cs_two hAB he hvA hve hw hwe))
        rintro ((a | u) | b) hx ((a' | u') | b') hy
        · obtain ⟨p, hp⟩ := D₁.conn e he ⟨v, hvA, hve⟩ a hx a' hy
          exact ⟨p.map (f1 D₁ D₂), map_support _ p (fun y hy => hp y hy)⟩
        · exact absurd hy hR'
        · exact absurd hy (hnot b')
        · exact absurd hx hR'
        · exact absurd hx hR'
        · exact absurd hx hR'
        · exact absurd hx (hnot b)
        · exact absurd hx (hnot b)
        · exact absurd hx (hnot b)
      · have hnot : ∀ a, e ∉ D₁.B a := fun a hea => by
          obtain ⟨w, hw, hwe⟩ := D₁.only a e hea
          exact hR' (Finset.mem_union_left _ (cs_two hAB he hw hwe hvB hve))
        rintro ((a | u) | b) hx ((a' | u') | b') hy
        · exact absurd hx (hnot a)
        · exact absurd hx (hnot a)
        · exact absurd hx (hnot a)
        · exact absurd hx hR'
        · exact absurd hx hR'
        · exact absurd hx hR'
        · exact absurd hy (hnot a')
        · exact absurd hy hR'
        · obtain ⟨p, hp⟩ := D₂.conn e he ⟨v, hvB, hve⟩ b hx b' hy
          exact ⟨p.map (f2 D₁ D₂), map_support _ p (fun y hy => hp y hy)⟩
  root := by
    intro e he
    obtain ⟨hE, u, hu, x, hx, rfl⟩ := Finset.mem_filter.1 he
    have hxA : x ∉ A := fun h => hx (Finset.mem_union_left _ h)
    have hxB : x ∉ B := fun h => hx (Finset.mem_union_right _ h)
    rcases Finset.mem_union.1 hu with hu | hu
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hE, u, hu, x, hxA, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hE, u, hu, x, hxB, rfl⟩)
  size := by
    rintro ((a | _) | b)
    · left
      rcases D₁.size a with h | ⟨-, h1⟩
      · exact h
      · exact (Finset.card_le_card ((D₁.single_sub h1 a).trans Finset.subset_union_left)).trans hR
    · left; exact hR
    · left
      rcases D₂.size b with h | ⟨-, h1⟩
      · exact h
      · exact (Finset.card_le_card ((D₂.single_sub h1 b).trans Finset.subset_union_right)).trans hR

end Merge


section Build
variable {steps : List (Finset (Fin n) × Finset (Fin n))}

theorem build (G : SimpleGraph (Fin n)) (C : ℕ) (hv : Valid steps)
    (hC : ∀ j < steps.length, (cs G (sS steps j)).card ≤ C) :
    ∀ k ≤ steps.length, ∀ X ∈ PP steps k, Nonempty (RTD G C X) := by
  intro k
  induction k with
  | zero =>
    intro _ X hX
    rw [PP_zero] at hX
    simp only [Finset.mem_image] at hX
    obtain ⟨v, _, rfl⟩ := hX
    exact ⟨leaf G C v⟩
  | succ k ih =>
    intro hk X hX
    have hk' : k < steps.length := by omega
    obtain ⟨hA, hB, hAB⟩ := valid_k hv hk'
    have hP := (inv hv k (by omega)).1
    rw [PP_succ hk'] at hX
    unfold mergeP at hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · obtain ⟨D₁⟩ := ih (by omega) _ hA
      obtain ⟨D₂⟩ := ih (by omega) _ hB
      have hdisj := hP.disj _ hA _ hB hAB
      have hcard : ∀ Y ∈ PP steps k, 2 ≤ Y.card → (cs G Y).card ≤ C := by
        intro Y hY h2
        rcases origin hv k (by omega) Y hY with h | ⟨j, hj, rfl⟩
        · omega
        · exact hC j (by omega)
      refine ⟨mergeR D₁ D₂ hdisj (card_union_cs G C hdisj (hP.ne _ hA) (hP.ne _ hB)
        (hcard _ hA) (hcard _ hB) (hC k hk'))⟩
    · exact ih (by omega) X hX

end Build

theorem main {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ max (2 * contrComplexity G steps) 1) := by
  set C := contrComplexity G steps
  have hv : Valid steps := fun k hk => ⟨(hs.1 k hk).1, (hs.1 k hk).2.1, (hs.1 k hk).2.2.1⟩
  have hC : ∀ j < steps.length, (cs G (sS steps j)).card ≤ C := by
    intro j hj
    rw [← card_cut_eq]
    unfold sS sA sB
    rw [getD_eq hj]
    exact le_foldr_max _ _ (List.mem_map.2 ⟨steps[j], List.getElem_mem hj, rfl⟩)
  obtain ⟨v₀⟩ := hG.nonempty
  have hPfin := (inv hv steps.length le_rfl).1
  obtain ⟨X, hX, hv₀⟩ := hPfin.cover v₀
  have hall : ∀ w, w ∈ X := by
    intro w
    have hX' : X ∈ contrParts steps := by
      have := hX; unfold PP at this; rwa [List.take_length] at this
    exact hs.2 X hX' v₀ hv₀ w (hG.preconnected v₀ w)
  obtain ⟨D⟩ := build G C hv hC steps.length le_rfl X hX
  have touch : ∀ e : Sym2 (Fin n), ∃ v ∈ X, v ∈ e := by
    intro e
    induction e using Sym2.ind with
    | h a b => exact ⟨a, hall a, Sym2.mem_mk_left a b⟩
  refine ⟨D.ι, D.fi, D.T, D.B, D.tree, D.sub, fun e he => D.cover e he (touch e), ?_, ?_, ?_⟩
  · rintro e₁ he₁ e₂ he₂ ⟨v, h1, h2⟩
    exact D.adj e₁ he₁ e₂ he₂ ⟨v, hall v, h1, h2⟩
  · intro e he
    obtain ⟨i, hi⟩ := D.cover e he (touch e)
    exact connected_of_WC ⟨i, hi⟩ (D.conn e he (touch e))
  · intro i
    rcases D.size i with h | ⟨-, h1⟩
    · exact h
    · have hsub := D.single_sub h1 i
      have hcs : cs G X = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        obtain ⟨-, -, -, x, hx, -⟩ := Finset.mem_filter.1 he
        exact hx (hall x)
      rw [hcs] at hsub
      rw [Finset.subset_empty.1 hsub]; simp

end AgnosticTNS.Aux.MT2pf

open AgnosticTNS.Aux.MT2pf in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ max (2 * contrComplexity G steps) 1) :=
  main G hG steps hs
