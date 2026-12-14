-- Prove2me | solution 4 for MatousekLP.Integrality.konig
-- status  : ACCEPTED   (prove)
-- author  : @Noah Amsel
-- created : 2026-12-14T03:38:39.305478+00:00
-- url     : https://prove2.me/submissions/82772cde-a359-426b-91f2-7ebc74076d72

import Mathlib
import Theorems.hex_85.hex_fd.Thm_AppliedComb_Posets_dilworth
import Theorems.hex_b6.hex_32.Thm_LefebvreLemmas_graph_matching_card_le_vertex_cover
import Definitions.hex_7d.hex_e7.Def_MatousekLP_Integrality_BipartiteGraph

/-!
# Bridge: Dilworth's theorem ⇒ König's theorem

Target: `MatousekLP.Integrality.konig` (d6915922). Sources: `AppliedComb.Posets.dilworth`
(85fd1f07) and the weak-duality lemma `LefebvreLemmas.graph_matching_card_le_vertex_cover`
(b6326dc5).

Reichmeider, *The Equivalence of Some Combinatorial Matching Theorems* (PhD thesis, Adelphi
University, 1978), Theorem 4-2 (p. 69), uses the same poset. There Dilworth gives `α₁ = β₀` and
Gallai's identities (Theorem 1-4, p. 23) turn that into `α₀ = β₁`; here the two counts below do the
same job directly. Let `X, Y` be a bipartition of `G`, and order `V` by `p < q` iff `p ∈ X`,
`q ∈ Y` and `p ~ q`. In this poset two points on the same side are never comparable.

* By Dilworth there is a partition into `w = width` chains. A chain has at most one point per
  side, so at most two points, and a two-point chain is an edge. The two-point chains are
  disjoint edges, i.e. a matching `M`. Counting points gives `|V| ≤ w + |M|`.
* The complement `C` of a maximum antichain is a vertex cover, since an edge inside the antichain
  would be a comparable pair. So `|C| + w ≤ |V|`, hence `|C| ≤ |M|`.
* Weak duality bounds every matching by every cover. So `|M| = |C|`, `M` is a maximum matching
  and `C` is a minimum cover.

Only the first conjunct of Dilworth is used. The poset lives on a type synonym `BipPoset G Y`,
with `G` re-typed there as `Gs G Y`; both are definitionally the originals. A point's side is
read off from membership in `Y`.
-/

open Finset AppliedComb.Posets MatousekLP.Integrality

namespace DilworthToKonig

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (Y : Finset V)

/-- `V`, to be ordered by the edges of `G` from outside `Y` into `Y`. -/
def BipPoset (_G : SimpleGraph V) (_Y : Finset V) : Type _ := V

/-- The side of a point: `true` on `Y`. -/
def side (p : BipPoset G Y) : Bool := decide ((show V from p) ∈ Y)

/-- `G` on the synonym. -/
def Gs : SimpleGraph (BipPoset G Y) := G

instance [Fintype V] : Fintype (BipPoset G Y) := inferInstanceAs (Fintype V)

instance : DecidableEq (BipPoset G Y) := inferInstanceAs (DecidableEq V)

instance : PartialOrder (BipPoset G Y) where
  le p q := p = q ∨ (side G Y p = false ∧ side G Y q = true ∧ (Gs G Y).Adj p q)
  le_refl _ := Or.inl rfl
  le_trans p q r := by
    rintro (rfl | ⟨hp, hq, hpq⟩) (rfl | ⟨hq', hr, hqr⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hq', hr, hqr⟩
    · exact Or.inr ⟨hp, hq, hpq⟩
    · exact absurd (hq.symm.trans hq') (by decide)
  le_antisymm p q := by
    rintro (rfl | ⟨hp, hq, -⟩) (h | ⟨hq', -, -⟩)
    · rfl
    · rfl
    · exact h.symm
    · exact absurd (hq.symm.trans hq') (by decide)

theorem le_def {p q : BipPoset G Y} :
    p ≤ q ↔ p = q ∨ (side G Y p = false ∧ side G Y q = true ∧ (Gs G Y).Adj p q) := Iff.rfl

variable {G Y}

/-- Adjacent points, oriented from outside `Y` into `Y`. -/
theorem le_or_le_of_adj (hb : ∀ u v, G.Adj u v → (u ∈ Y ↔ v ∉ Y)) {p q : BipPoset G Y}
    (h : (Gs G Y).Adj p q) : p ≤ q ∨ q ≤ p := by
  have hs := hb p q h
  by_cases hp : (p : V) ∈ Y
  · exact Or.inr ((le_def G Y).2 (Or.inr ⟨by simpa [side] using hs.1 hp, by simpa [side], h.symm⟩))
  · exact Or.inl ((le_def G Y).2 (Or.inr ⟨by simpa [side], by
      simpa [side] using not_not.1 (mt hs.2 hp), h⟩))

/-- In a chain, a point is determined by its side. -/
theorem chain_eq_of_side_eq {s : Set (BipPoset G Y)} (hs : IsChain (· ≤ ·) s)
    {x y : BipPoset G Y} (hx : x ∈ s) (hy : y ∈ s) (h : side G Y x = side G Y y) : x = y := by
  by_contra hne
  rcases hs hx hy hne with hle | hle <;> rw [le_def] at hle
  · rcases hle with h' | ⟨h1, h2, -⟩
    · exact hne h'
    · rw [h1, h2] at h; exact absurd h (by decide)
  · rcases hle with h' | ⟨h1, h2, -⟩
    · exact hne h'.symm
    · rw [h1, h2] at h; exact absurd h (by decide)

theorem chain_card_le_two {s : Finset (BipPoset G Y)}
    (hs : IsChain (· ≤ ·) (s : Set (BipPoset G Y))) : s.card ≤ 2 := by
  have := card_le_card_of_injOn (side G Y) (t := (univ : Finset Bool))
    (fun _ _ => mem_univ _) (by intro x hx y hy h; exact chain_eq_of_side_eq hs hx hy h)
  simpa using this

/-- The off-diagonal unordered pairs of a finset: for a chain, its edge if it has two points. -/
def pairs (s : Finset (BipPoset G Y)) : Finset (Sym2 (BipPoset G Y)) :=
  s.sym2.filter fun e => ¬ e.IsDiag

theorem mem_pairs {s : Finset (BipPoset G Y)} {x y : BipPoset G Y} :
    s(x, y) ∈ pairs s ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y := by
  simp [pairs, Sym2.mk_isDiag_iff, and_assoc]

theorem card_le_one_add_pairs {s : Finset (BipPoset G Y)}
    (hs : IsChain (· ≤ ·) (s : Set (BipPoset G Y))) : s.card ≤ 1 + (pairs s).card := by
  rcases Nat.lt_or_ge 1 s.card with h | h
  · obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.1 h
    have := card_pos.2 ⟨_, mem_pairs.2 ⟨hx, hy, hne⟩⟩
    have := chain_card_le_two hs
    omega
  · omega

/-- A chain has at most one off-diagonal pair. -/
theorem pairs_eq {s : Finset (BipPoset G Y)} (hs : IsChain (· ≤ ·) (s : Set (BipPoset G Y)))
    {e f : Sym2 (BipPoset G Y)} (he : e ∈ pairs s) (hf : f ∈ pairs s) : e = f := by
  induction e using Sym2.ind with | h a b => ?_
  induction f using Sym2.ind with | h c d => ?_
  obtain ⟨ha, hb, hab⟩ := mem_pairs.1 he
  obtain ⟨hc, hd, hcd⟩ := mem_pairs.1 hf
  have hside : ∀ {x y}, x ∈ s → y ∈ s → x ≠ y → side G Y x ≠ side G Y y :=
    fun hx hy hxy h => hxy (chain_eq_of_side_eq hs hx hy h)
  have bool : ∀ p q r t : Bool, p ≠ q → r ≠ t → (r = p ∧ t = q) ∨ (r = q ∧ t = p) := by decide
  rcases bool _ _ _ _ (hside ha hb hab) (hside hc hd hcd) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [chain_eq_of_side_eq hs hc ha h1, chain_eq_of_side_eq hs hd hb h2]
  · rw [chain_eq_of_side_eq hs hc hb h1, chain_eq_of_side_eq hs hd ha h2, Sym2.eq_swap]

theorem pairs_subset {s : Finset (BipPoset G Y)} {e : Sym2 (BipPoset G Y)} (he : e ∈ pairs s) :
    ∀ x ∈ e, x ∈ s := by
  induction e using Sym2.ind with | h a b => ?_
  obtain ⟨ha, hb, -⟩ := mem_pairs.1 he
  intro x hx
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption

/-- The two-point parts of a chain partition form a matching that accounts for the rest. -/
theorem exists_matching [Fintype V] {k : ℕ} (C : Fin k → Finset (BipPoset G Y))
    (hC : IsChainPartition C) :
    ∃ M : Finset (Sym2 V), (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f) ∧
      Fintype.card (BipPoset G Y) ≤ k + M.card := by
  obtain ⟨hch, hdis, hcov⟩ := hC
  let M := univ.biUnion fun i => pairs (C i)
  have hMcard : M.card = ∑ i, (pairs (C i)).card := by
    apply card_biUnion
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hi hj
    induction e using Sym2.ind with | h a b => ?_
    exact Finset.disjoint_left.1 (hdis i j hij) (mem_pairs.1 hi).1 (mem_pairs.1 hj).1
  have hcard : Fintype.card (BipPoset G Y) = ∑ i, (C i).card := by
    have : univ.biUnion C = univ := eq_univ_of_forall fun x => by
      obtain ⟨i, hi⟩ := hcov x
      exact mem_biUnion.2 ⟨i, mem_univ _, hi⟩
    rw [← card_univ, ← this, card_biUnion]
    intro i _ j _ hij
    exact hdis i j hij
  have hle : ∑ i, (C i).card ≤ ∑ i, (1 + (pairs (C i)).card) :=
    sum_le_sum fun i _ => card_le_one_add_pairs (hch i)
  rw [sum_add_distrib] at hle
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  have hk : Fintype.card (BipPoset G Y) ≤ k + M.card := by omega
  refine ⟨M, ?_, ?_, hk⟩
  · intro e he
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    induction e using Sym2.ind with | h a b => ?_
    obtain ⟨ha, hb, hab⟩ := mem_pairs.1 hi
    rcases hch i ha hb hab with h | h
    · rcases h with h | ⟨-, -, h⟩
      · exact absurd h hab
      · exact h
    · rcases h with h | ⟨-, -, h⟩
      · exact absurd h.symm hab
      · exact h.symm
  · intro e he f hf x hxe hxf
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hf
    by_cases hij : i = j
    · subst hij; exact pairs_eq (hch i) hi hj
    · exact absurd (pairs_subset hj x hxf)
        (Finset.disjoint_left.1 (hdis i j hij) (pairs_subset hi x hxe))

theorem exists_antichain_card_eq_width (α : Type*) [PartialOrder α] [Fintype α] :
    ∃ A : Finset α, IsAntichain (· ≤ ·) (A : Set α) ∧ A.card = width α := by
  classical
  unfold width
  obtain ⟨A, hA, h⟩ := exists_mem_eq_sup
    ((univ : Finset (Finset α)).filter fun A : Finset α => IsAntichain (· ≤ ·) (A : Set α))
    ⟨∅, mem_filter.2 ⟨mem_univ _, by simp [IsAntichain]⟩⟩ Finset.card
  exact ⟨A, (mem_filter.1 hA).2, h.symm⟩

/-- The complement of a maximum antichain is a vertex cover. -/
theorem exists_cover [Fintype V] (hb : ∀ u v, G.Adj u v → (u ∈ Y ↔ v ∉ Y)) :
    ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧
      C.card + width (BipPoset G Y) ≤ Fintype.card (BipPoset G Y) := by
  obtain ⟨A, hA, hAw⟩ := exists_antichain_card_eq_width (BipPoset G Y)
  let C : Finset (BipPoset G Y) := Aᶜ
  have hcov : ∀ x y : BipPoset G Y, (Gs G Y).Adj x y → x ∈ C ∨ y ∈ C := by
    intro x y hxy
    by_contra hcon
    simp only [C, mem_compl, not_or, not_not] at hcon
    have hne : x ≠ y := G.ne_of_adj hxy
    rcases le_or_le_of_adj hb hxy with h | h
    · exact hA hcon.1 hcon.2 hne h
    · exact hA hcon.2 hcon.1 hne.symm h
  have hcard : C.card + width (BipPoset G Y) ≤ Fintype.card (BipPoset G Y) := by
    simp only [C]
    rw [card_compl, ← hAw]
    have : A.card ≤ Fintype.card (BipPoset G Y) := card_le_univ A
    omega
  exact ⟨C, fun x y h => hcov x y h, hcard⟩

theorem isMatching_iff {M : Finset (Sym2 V)} : IsMatching G M ↔
    (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f := by
  refine and_congr_right fun _ => ⟨fun h e he f hf v hve hvf => ?_, fun h v => ?_⟩
  · exact card_le_one.1 (h v) e (mem_filter.2 ⟨he, hve⟩) f (mem_filter.2 ⟨hf, hvf⟩)
  · exact card_le_one.2 fun e he f hf =>
      h e (mem_filter.1 he).1 f (mem_filter.1 hf).1 v (mem_filter.1 he).2 (mem_filter.1 hf).2

end DilworthToKonig

open DilworthToKonig in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBipartite G) :
    ∃ M : Finset (Sym2 V), IsMatching G M ∧
      (∀ M' : Finset (Sym2 V), IsMatching G M' → M'.card ≤ M.card) ∧
      ∃ C : Finset V, G.IsVertexCover (C : Set V) ∧
        (∀ C' : Finset V, G.IsVertexCover (C' : Set V) → C.card ≤ C'.card) ∧
        M.card = C.card := by
  obtain ⟨X, Y, hXY, -, hE⟩ := hG
  have hb : ∀ u v, G.Adj u v → (u ∈ Y ↔ v ∉ Y) := fun u v h => by
    rcases hE u v h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact iff_of_false (Finset.disjoint_left.1 hXY hu) (not_not.2 hv)
    · exact iff_of_true hu (Finset.disjoint_left.1 hXY hv)
  have wd : ∀ M', IsMatching G M' → ∀ C' : Finset V, G.IsVertexCover (C' : Set V) →
      M'.card ≤ C'.card := fun M' hM' C' hC' =>
    LefebvreLemmas.graph_matching_card_le_vertex_cover G (isMatching_iff.1 hM').1
      (isMatching_iff.1 hM').2 fun _ _ h => hC' h
  obtain ⟨⟨P, hP⟩, -⟩ := dilworth (BipPoset G Y)
  obtain ⟨M, hMe, hMd, h1⟩ := exists_matching P hP
  obtain ⟨C, hC, h2⟩ := exists_cover hb
  have hM : IsMatching G M := isMatching_iff.2 ⟨hMe, hMd⟩
  have h3 := wd M hM C hC
  exact ⟨M, hM, fun M' hM' => (wd M' hM' C hC).trans (by omega), C, hC,
    fun C' hC' => (by omega : C.card ≤ M.card).trans (wd M hM C' hC'), by omega⟩
