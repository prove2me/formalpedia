-- Prove2me | solution 1 for GenTuranHard.ineq_4_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:32:30.545565+00:00
-- url     : https://prove2.me/submissions/a4eb65ac-e20d-4e25-bf0e-795754253018

import Mathlib
import Definitions.hex_90.hex_f8.Def_GenTuranHard_FinGraph


open Finset SimpleGraph

namespace GenTuranHardAux

variable {W V : Type} {T : SimpleGraph W} {A : SimpleGraph V}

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

lemma bad_card [DecidableEq V] [DecidableEq W] (i j : W) (hij : i ≠ j) :
    #{φ : W → V | φ i = φ j} ≤ Fintype.card V ^ (Fintype.card W - 1) := by
  let r : (W → V) → ({k : W // k ≠ i} → V) := fun φ k => φ k
  have hr : Set.InjOn r {φ : W → V | φ i = φ j} := by
    intro φ hφ ψ hψ h
    funext k
    by_cases hk : k = i
    · subst hk
      have := congrFun h ⟨j, hij.symm⟩
      simp only [Set.mem_ofPred_eq] at hφ hψ
      rw [hφ, hψ]; exact this
    · exact congrFun h ⟨k, hk⟩
  calc #{φ : W → V | φ i = φ j} ≤ #(univ : Finset ({k : W // k ≠ i} → V)) := by
        apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
        intro φ hφ ψ hψ h
        exact hr (by simpa using hφ) (by simpa using hψ) h
    _ = Fintype.card V ^ (Fintype.card W - 1) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma noninj_card :
    Nat.card {φ : T →g A // ¬ Function.Injective φ} ≤
      Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 1) := by
  classical
  have h1 : Nat.card {φ : T →g A // ¬ Function.Injective φ} ≤
      #{φ : W → V | ¬ Function.Injective φ} := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective (fun φ => ⟨φ.1, by simpa using φ.2⟩)
    intro φ ψ h
    apply Subtype.ext
    exact DFunLike.coe_injective (congrArg Subtype.val h)
  have h2 : ({φ : W → V | ¬ Function.Injective φ} : Finset (W → V)) ⊆
      (univ : Finset (W × W)).biUnion (fun p => {φ : W → V | p.1 ≠ p.2 ∧ φ p.1 = φ p.2}) := by
    intro φ hφ
    simp only [mem_filter, mem_univ, true_and, Function.Injective, not_forall] at hφ
    obtain ⟨a, b, h, hne⟩ := hφ
    simp only [mem_biUnion, mem_univ, mem_filter, true_and]
    exact ⟨(a, b), hne, h⟩
  have h3 : ∀ p : W × W, #{φ : W → V | p.1 ≠ p.2 ∧ φ p.1 = φ p.2} ≤
      Fintype.card V ^ (Fintype.card W - 1) := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [hp]
    · refine le_trans (card_le_card ?_) (bad_card p.1 p.2 hp)
      intro φ hφ
      simp only [mem_filter, mem_univ, true_and] at hφ ⊢
      exact hφ.2
  calc _ ≤ _ := h1
    _ ≤ _ := card_le_card h2
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p : W × W, Fintype.card V ^ (Fintype.card W - 1) := sum_le_sum fun p _ => h3 p
    _ = _ := by simp [Fintype.card_prod, sq]

lemma hom_split :
    Nat.card (T →g A) = A.labelledCopyCount T +
      Nat.card {φ : T →g A // ¬ Function.Injective φ} := by
  classical
  have : Nat.card {φ : T →g A // Function.Injective φ} = A.labelledCopyCount T := by
    rw [labelledCopyCount, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun f => ⟨f.1, f.2⟩, invFun := fun f => ⟨f.1, f.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [← this, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _)]

end GenTuranHardAux

open GenTuranHardAux in
theorem solution {W V : Type} [Fintype W] [Fintype V] (T : SimpleGraph W) (A : SimpleGraph V) :
    ((Nat.card (T ≃g T) : ℝ) * (A.copyCount T : ℝ) ≤ (GenTuranHard.homCount T A : ℝ)) ∧
      (GenTuranHard.homCount T A : ℝ) - (Nat.card (T ≃g T) : ℝ) * (A.copyCount T : ℝ) ≤
        (Fintype.card W : ℝ) ^ 2 * (Fintype.card V : ℝ) ^ (Fintype.card W - 1) := by
  have h1 := hom_split (T := T) (A := A)
  have h2 := noninj_card (T := T) (A := A)
  rw [labelled_eq] at h1
  unfold GenTuranHard.homCount
  rw [h1]
  push_cast
  refine ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), ?_⟩
  have : (Nat.card {φ : T →g A // ¬ Function.Injective φ} : ℝ) ≤
      ((Fintype.card W ^ 2 * Fintype.card V ^ (Fintype.card W - 1) : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast at this
  linarith
