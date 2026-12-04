-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.c4_codegree_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:30:11.853097+00:00
-- url     : https://prove2.me/submissions/5457e4d5-560c-426e-b5ff-c17349c81604

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting

open Finset SimpleGraph

namespace EvenCycleC4Aux

section Template

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma comp_iso_toSubgraph (f : Copy T A) (σ : T ≃g T) :
    (f.comp σ.toCopy).toSubgraph = f.toSubgraph := by
  ext u v
  · simp only [toSubgraph_verts, Copy.coe_comp]
    show u ∈ Set.range (f ∘ σ) ↔ _
    rw [σ.surjective.range_comp]
  · simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom, Copy.comp_apply]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ x, σ y, σ.map_adj_iff.mpr h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_adj_iff.mpr h, by simp, by simp⟩

variable [Fintype W] [Fintype V]

omit [Fintype V] in
lemma fiber_card (f : Copy T A) [Fintype (Copy T A)] [DecidableEq A.Subgraph] :
    #{g : Copy T A | g.toSubgraph = f.toSubgraph} = Nat.card (T ≃g T) := by
  classical
  have hmem : ∀ g : Copy T A, g.toSubgraph = f.toSubgraph → ∀ a, ∃ b, f b = g a := by
    intro g hg a
    have : g a ∈ g.toSubgraph.verts := by rw [toSubgraph_verts]; exact ⟨a, rfl⟩
    rw [hg, toSubgraph_verts] at this
    exact this
  let Φ : (T ≃g T) → {g : Copy T A // g.toSubgraph = f.toSubgraph} :=
    fun σ => ⟨f.comp σ.toCopy, comp_iso_toSubgraph f σ⟩
  have hinj : Function.Injective Φ := by
    intro σ τ h
    ext a
    have := congrArg (fun g : {g : Copy T A // g.toSubgraph = f.toSubgraph} => g.1 a) h
    exact f.injective (by simpa [Φ, Copy.comp_apply] using this)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    choose s hs using hmem g hg
    have sinj : Function.Injective s := by
      intro a b h
      apply g.injective
      simp only [Copy.coe_toHom]
      rw [← hs a, ← hs b, h]
    let e : W ≃ W := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    let σ : T ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change T.Adj (s a) (s b) ↔ T.Adj a b
          rw [← toSubgraph_adj f, hs, hs, ← hg, toSubgraph_adj] }
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext a
    simp [Φ, Copy.comp_apply, σ, e, hs]
  rw [Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma labelled_eq : A.labelledCopyCount T = Nat.card (T ≃g T) * A.copyCount T := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph, labelledCopyCount]
  rw [show Fintype.card (Copy T A) = #(univ : Finset (Copy T A)) from rfl,
    card_eq_sum_card_image Copy.toSubgraph univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact fiber_card f

end Template

lemma aut_c4 : Nat.card (cycleGraph 4 ≃g cycleGraph 4) = 8 := by
  let e : (cycleGraph 4 ≃g cycleGraph 4) ≃ {σ : Equiv.Perm (Fin 4) //
      ∀ a b, (cycleGraph 4).Adj (σ a) (σ b) ↔ (cycleGraph 4).Adj a b} :=
    { toFun := fun σ => ⟨σ.toEquiv, fun a b => σ.map_rel_iff'⟩
      invFun := fun s => ⟨s.1, fun {a b} => s.2 a b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- 4-tuples `(a, x, b, y)` forming a labelled 4-cycle `a x b y`. -/
def c4Set : Finset (V × V × V × V) :=
  univ.filter (fun q => q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ G.Adj q.1 q.2.1 ∧
    G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)

lemma c4_mem (f : Copy (cycleGraph 4) G) : (f 0, f 1, f 2, f 3) ∈ c4Set G := by
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
    fun i j h => f.toHom.map_adj h
  simp only [c4Set, mem_filter, mem_univ, true_and]
  exact ⟨fun h => absurd (f.injective h) (by decide), fun h => absurd (f.injective h)
    (by decide), hadj 0 1 (by decide), hadj 1 2 (by decide), hadj 2 3 (by decide),
    hadj 3 0 (by decide)⟩

lemma c4_adj (q : V × V × V × V) (hq : q ∈ c4Set G) (i j : Fin 4)
    (h : (cycleGraph 4).Adj i j) :
    G.Adj (![q.1, q.2.1, q.2.2.1, q.2.2.2] i) (![q.1, q.2.1, q.2.2.1, q.2.2.2] j) := by
  obtain ⟨a, x, b, y⟩ := q
  simp only [c4Set, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hq
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

lemma c4_inj (q : V × V × V × V) (hq : q ∈ c4Set G) :
    Function.Injective ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
  obtain ⟨a, x, b, y⟩ := q
  simp only [c4Set, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hq
  have := G.ne_of_adj h1
  have := G.ne_of_adj h2
  have := G.ne_of_adj h3
  have := G.ne_of_adj h4
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The labelled C₄ through `a x b y`. -/
def c4Copy (q : V × V × V × V) (hq : q ∈ c4Set G) : Copy (cycleGraph 4) G :=
  ⟨⟨![q.1, q.2.1, q.2.2.1, q.2.2.2], fun {i j} h => c4_adj G q hq i j h⟩, c4_inj G q hq⟩

/-- Labelled C₄'s are the 4-tuples of `c4Set`. -/
def c4Equiv : Copy (cycleGraph 4) G ≃ {q // q ∈ c4Set G} where
  toFun f := ⟨(f 0, f 1, f 2, f 3), c4_mem G f⟩
  invFun q := c4Copy G q.1 q.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    obtain ⟨⟨a, x, b, y⟩, hq⟩ := q
    rfl

lemma labelled_card : G.labelledCopyCount (cycleGraph 4) = #(c4Set G) := by
  classical
  have h := (Fintype.card_congr (c4Equiv G)).trans (Fintype.card_coe _)
  unfold labelledCopyCount
  convert h using 2

lemma fiber_c4 (a b : V) (hab : a ≠ b) :
    #((c4Set G).filter (fun q => (q.1, q.2.2.1) = (a, b))) =
      #((G.neighborFinset a ∩ G.neighborFinset b).offDiag) := by
  refine card_nbij' (fun q => (q.2.1, q.2.2.2)) (fun p => (a, p.1, b, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a', x, b', y⟩ hq
    simp only [c4Set, mem_filter, mem_univ, true_and, Prod.mk.injEq, coe_filter,
      Set.mem_ofPred_eq] at hq
    obtain ⟨⟨-, hxy, h1, h2, h3, h4⟩, rfl, rfl⟩ := hq
    simp only [coe_offDiag, Set.mem_offDiag, coe_inter, Set.mem_inter_iff, mem_coe,
      mem_neighborFinset]
    exact ⟨⟨h1, h2.symm⟩, ⟨h4.symm, h3⟩, hxy⟩
  · rintro ⟨x, y⟩ hp
    simp only [coe_offDiag, Set.mem_offDiag, coe_inter, Set.mem_inter_iff, mem_coe,
      mem_neighborFinset] at hp
    obtain ⟨⟨h1, h2⟩, ⟨h4, h3⟩, hxy⟩ := hp
    simp only [c4Set, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      and_true]
    exact ⟨hab, hxy, h1, h2.symm, h3, h4.symm⟩
  · rintro ⟨a', x, b', y⟩ hq
    simp only [c4Set, mem_filter, mem_univ, true_and, Prod.mk.injEq, coe_filter,
      Set.mem_ofPred_eq] at hq
    obtain ⟨-, rfl, rfl⟩ := hq
    rfl
  · rintro ⟨x, y⟩ -
    rfl

/-- Labelled C₄'s: ordered pairs `(a, b)` of distinct vertices, then two distinct common
neighbours. -/
lemma labelled_sum : G.labelledCopyCount (cycleGraph 4) =
    ∑ q ∈ (univ : Finset V).offDiag,
      (EvenCycleTuran.C4Count.codeg G q.1 q.2 * EvenCycleTuran.C4Count.codeg G q.1 q.2 -
        EvenCycleTuran.C4Count.codeg G q.1 q.2) := by
  rw [labelled_card, card_eq_sum_card_fiberwise (f := fun q => (q.1, q.2.2.1))
    (t := (univ : Finset V).offDiag)]
  · refine sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    rw [fiber_c4 G a b (by simpa using hab), offDiag_card]
    rfl
  · rintro ⟨a, x, b, y⟩ hq
    simp only [c4Set, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp [hq.1]

lemma sum_offDiag_sym2 (g : V → V → ℕ) (hg : ∀ a b, g a b = g b a) :
    ∑ q ∈ (univ : Finset V).offDiag, g q.1 q.2 =
      2 * ∑ p ∈ EvenCycleTuran.EvenCount.offDiagPairs V, Sym2.lift ⟨g, hg⟩ p := by
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset V).offDiag)
    (t := EvenCycleTuran.EvenCount.offDiagPairs V) (g := fun q => s(q.1, q.2))]
  · rw [mul_sum]
    refine sum_congr rfl ?_
    intro p hp
    induction p using Sym2.ind with
    | _ a b =>
    simp only [EvenCycleTuran.EvenCount.offDiagPairs, mem_filter, mem_univ, true_and,
      Sym2.mk_isDiag_iff] at hp
    have hfib : (univ : Finset V).offDiag.filter (fun q => s(q.1, q.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_offDiag, mem_univ, true_and, Sym2.eq_iff, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Ne.symm hp, Or.inr ⟨rfl, rfl⟩⟩
    rw [sum_congr rfl (g := fun _ => g a b), sum_const, hfib, card_pair, smul_eq_mul]
    · rfl
    · intro h; exact hp (by simpa using congrArg Prod.fst h)
    · rintro ⟨x, y⟩ hq
      simp only [mem_filter, Sym2.eq_iff] at hq
      rcases hq.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hg _ _
  · rintro ⟨x, y⟩ hq
    simp only [mem_offDiag, mem_univ, true_and] at hq
    simpa [EvenCycleTuran.EvenCount.offDiagPairs] using hq

end EvenCycleC4Aux

open EvenCycleC4Aux in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.copyCount (cycleGraph 4) =
      ∑ p ∈ EvenCycleTuran.EvenCount.offDiagPairs V,
        (EvenCycleTuran.EvenCount.codegPair G p).choose 2 := by
  have h1 := labelled_eq (T := cycleGraph 4) (A := G)
  rw [aut_c4, labelled_sum] at h1
  have hc : ∀ c : ℕ, c * c - c = 2 * c.choose 2 := by
    intro c
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd,
      Nat.mul_sub_one]
  simp only [hc] at h1
  have hsym : ∀ a b, 2 * (EvenCycleTuran.C4Count.codeg G a b).choose 2 =
      2 * (EvenCycleTuran.C4Count.codeg G b a).choose 2 := by
    intro a b
    simp only [EvenCycleTuran.C4Count.codeg, inter_comm]
  rw [sum_offDiag_sym2 (fun a b => 2 * (EvenCycleTuran.C4Count.codeg G a b).choose 2) hsym]
    at h1
  have h2 : ∑ p ∈ EvenCycleTuran.EvenCount.offDiagPairs V,
      Sym2.lift ⟨fun a b => 2 * (EvenCycleTuran.C4Count.codeg G a b).choose 2, hsym⟩ p =
      2 * ∑ p ∈ EvenCycleTuran.EvenCount.offDiagPairs V,
        (EvenCycleTuran.EvenCount.codegPair G p).choose 2 := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro p _
    induction p using Sym2.ind with
    | _ a b => rfl
  omega
