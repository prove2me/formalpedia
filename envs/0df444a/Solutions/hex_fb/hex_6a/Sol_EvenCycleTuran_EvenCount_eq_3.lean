-- Prove2me | solution 1 for EvenCycleTuran.EvenCount.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:35:32.146365+00:00
-- url     : https://prove2.me/submissions/5cd5a914-4fc1-40b3-9290-28d24d75e0f4

import Mathlib
import Definitions.hex_05.hex_2b.Def_EvenCycleTuran_EvenCount_Setting

open Finset SimpleGraph

namespace EvenCountEq3Aux

section Template

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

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

/-- Rotations and reflections give `2n` automorphisms of `C_n` for `n ≥ 3`. -/
lemma aut_ge (m : ℕ) : 2 * (m + 3) ≤ Nat.card (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) := by
  let rot : Fin (m + 3) → (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) := fun a =>
    { toEquiv := Equiv.addRight a
      map_rel_iff' := by
        intro i j
        show (cycleGraph ((m + 1) + 2)).Adj (i + a) (j + a) ↔ (cycleGraph ((m + 1) + 2)).Adj i j
        rw [cycleGraph_adj, cycleGraph_adj]
        simp }
  let refl : Fin (m + 3) → (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) := fun a =>
    { toEquiv := Equiv.subLeft a
      map_rel_iff' := by
        intro i j
        show (cycleGraph ((m + 1) + 2)).Adj (a - i) (a - j) ↔ (cycleGraph ((m + 1) + 2)).Adj i j
        rw [cycleGraph_adj, cycleGraph_adj]
        rw [show a - i - (a - j) = j - i by abel, show a - j - (a - i) = i - j by abel]
        tauto }
  let Φ : Fin (m + 3) × Bool → (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) := fun p =>
    if p.2 then refl p.1 else rot p.1
  have h2 : (2 : Fin (m + 3)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hinj : Function.Injective Φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have h0 := congrArg (fun σ => σ 0) h
    have h1 := congrArg (fun σ => σ 1) h
    cases b <;> cases d <;> simp [Φ, rot, refl] at h0 h1 ⊢
    · exact h0
    · subst h0
      apply h2
      rw [show (2:Fin (m+3)) = (1 + a) - (a - 1) by abel, h1, sub_self]
    · subst h0
      apply h2
      rw [show (2:Fin (m+3)) = (1 + a) - (a - 1) by abel, h1, sub_self]
    · exact h0
  have : Finite (cycleGraph (m + 3) ≃g cycleGraph (m + 3)) :=
    Finite.of_injective (fun σ => (σ : Fin (m + 3) → Fin (m + 3)))
      (fun a b h => RelIso.ext (congrFun h))
  have := Nat.card_le_card_of_injective Φ hinj
  simpa [Nat.card_eq_fintype_card, mul_comm] using this

lemma aut_ge' (n : ℕ) (hn : 3 ≤ n) : 2 * n ≤ Nat.card (cycleGraph n ≃g cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact aut_ge m

lemma rot_val (l : ℕ) (j : Fin l) : ((finRotate l j : Fin l) : ℕ) = ((j : ℕ) + 1) % l := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by have := j.pos; omega⟩
  rw [finRotate_succ_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

lemma cyc_adj (n : ℕ) (hn : 2 ≤ n) (i j : Fin n)
    (h : (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) = n - 1 ∧ (j : ℕ) = 0)) : (cycleGraph n).Adj i j := by
  rw [cycleGraph_adj']
  right
  rw [Fin.coe_sub]
  rcases h with h | ⟨h1, h2⟩
  · rw [h, show n - i + (i + 1) = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [h1, h2, show n - (n - 1) + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma labelled_le (l : ℕ) (hl : 2 ≤ l) :
    G.labelledCopyCount (cycleGraph (2 * l)) ≤
      ∑ v : Fin l ↪ V, ∏ j : Fin l, EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) := by
  classical
  let ev : Fin l → Fin (2 * l) := fun j => ⟨2 * j, by omega⟩
  let od : Fin l → Fin (2 * l) := fun j => ⟨2 * j + 1, by omega⟩
  have hev : ∀ j, (cycleGraph (2 * l)).Adj (ev j) (od j) := fun j =>
    cyc_adj _ (by omega) _ _ (Or.inl rfl)
  have hod : ∀ j, (cycleGraph (2 * l)).Adj (od j) (ev (finRotate l j)) := by
    intro j
    apply cyc_adj _ (by omega)
    simp only [ev, od, rot_val]
    by_cases hj : (j : ℕ) + 1 < l
    · left; rw [Nat.mod_eq_of_lt hj]; ring
    · right
      have : (j : ℕ) + 1 = l := by omega
      rw [this, Nat.mod_self]; omega
  let S : Finset (Σ _ : Fin l ↪ V, Fin l → V) :=
    univ.sigma (fun v => Fintype.piFinset
      (fun j => G.neighborFinset (v j) ∩ G.neighborFinset (v (finRotate l j))))
  have hS : #S = ∑ v : Fin l ↪ V, ∏ j : Fin l,
      EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) := by
    simp only [S, card_sigma, Fintype.card_piFinset]
    rfl
  let F : Copy (cycleGraph (2 * l)) G → (Σ _ : Fin l ↪ V, Fin l → V) := fun f =>
    ⟨⟨fun j => f (ev j), fun a b h => by
        have := f.injective h
        simp only [ev, Fin.ext_iff] at this
        exact Fin.ext (by omega)⟩, fun j => f (od j)⟩
  have hmem : ∀ f, F f ∈ S := by
    intro f
    simp only [S, F, mem_sigma, mem_univ, true_and, Fintype.mem_piFinset, mem_inter,
      mem_neighborFinset, Function.Embedding.coeFn_mk]
    intro j
    exact ⟨f.toHom.map_adj (hev j), (f.toHom.map_adj (hod j)).symm⟩
  have hinj : Function.Injective F := by
    intro f g h
    simp only [F, Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2⟩ := h
    have he : ∀ j, f (ev j) = g (ev j) := fun j => by
      exact congrArg (fun e : Fin l ↪ V => e j) h1
    have ho : ∀ j, f (od j) = g (od j) := fun j => congrFun h2 j
    apply DFunLike.ext
    intro i
    obtain ⟨q, hq⟩ : ∃ q : Fin l, (i : ℕ) = 2 * q ∨ (i : ℕ) = 2 * q + 1 :=
      ⟨⟨i / 2, by omega⟩, by simp; omega⟩
    rcases hq with hq | hq
    · have : i = ev q := Fin.ext hq
      rw [this]; exact he q
    · have : i = od q := Fin.ext hq
      rw [this]; exact ho q
  rw [← hS, labelledCopyCount]
  have := Fintype.card_le_of_injective (fun f => (⟨F f, hmem f⟩ : {x // x ∈ S}))
    (fun a b h => hinj (congrArg Subtype.val h))
  rw [Fintype.card_coe] at this
  convert this

end EvenCountEq3Aux

open EvenCountEq3Aux

theorem solution (l : ℕ) (hl : 3 ≤ l) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((4 * l * G.copyCount (cycleGraph (2 * l)) : ℕ) : ℝ) ≤
        ∑ v : Fin l ↪ V, ∏ j : Fin l, (EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) : ℝ) ∧
      ∑ v : Fin l ↪ V, ∏ j : Fin l, (EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) : ℝ) ≤
        ∑ v : Fin l ↪ V,
          ((EvenCycleTuran.C4Count.codeg G (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) : ℝ) ^ 2 +
              (EvenCycleTuran.C4Count.codeg G (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) : ℝ) ^ 2) / 2 *
            ∏ j ∈ univ.filter (fun j : Fin l => 2 ≤ (j : ℕ)),
              (EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h1 : 4 * l * G.copyCount (cycleGraph (2 * l)) ≤
        G.labelledCopyCount (cycleGraph (2 * l)) := by
      rw [labelled_eq]
      have := aut_ge' (2 * l) (by omega)
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 := (h1.trans (labelled_le G l (by omega)))
    exact_mod_cast h2
  · refine sum_le_sum fun v _ => ?_
    have hrot : ∀ j : Fin l, (j : ℕ) + 1 < l → ((finRotate l j : Fin l) : ℕ) = j + 1 := by
      intro j hj; rw [rot_val, Nat.mod_eq_of_lt hj]
    have r0 : finRotate l ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (hrot _ (by simp; omega))
    have r1 : finRotate l ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext (hrot _ (by simp; omega))
    have hsplit : (univ.filter (fun j : Fin l => ¬ 2 ≤ (j : ℕ))) =
        {(⟨0, by omega⟩ : Fin l), ⟨1, by omega⟩} := by
      ext j; simp [Fin.ext_iff]; omega
    rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin l => 2 ≤ (j : ℕ)), hsplit,
      prod_pair (by simp [Fin.ext_iff])]
    rw [r0, r1]
    have hP : 0 ≤ ∏ j ∈ univ.filter (fun j : Fin l => 2 ≤ (j : ℕ)),
        (EvenCycleTuran.C4Count.codeg G (v j) (v (finRotate l j)) : ℝ) :=
      prod_nonneg fun j _ => by positivity
    set x := (EvenCycleTuran.C4Count.codeg G (v ⟨0, by omega⟩) (v ⟨1, by omega⟩) : ℝ)
    set y := (EvenCycleTuran.C4Count.codeg G (v ⟨1, by omega⟩) (v ⟨2, by omega⟩) : ℝ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x - y)]) hP
