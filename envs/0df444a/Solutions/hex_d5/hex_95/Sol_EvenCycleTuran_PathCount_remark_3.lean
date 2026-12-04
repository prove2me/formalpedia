-- Prove2me | solution 1 for EvenCycleTuran.PathCount.remark_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:30:40.36082+00:00
-- url     : https://prove2.me/submissions/e5bc3b43-a11b-4d7f-a4b7-94dbddf42c50

import Mathlib
import Definitions.hex_09.hex_49.Def_EvenCycleTuran_PathCount_Setting

open Finset SimpleGraph

namespace EvenCycleRemark3Aux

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

end EvenCycleRemark3Aux

namespace EvenCycleRemark3Aux

instance finiteAut {N : ℕ} (H : SimpleGraph (Fin N)) : Finite (H ≃g H) :=
  Finite.of_injective (fun e : H ≃g H => e.toEquiv)
    (fun _ _ h => RelIso.ext fun x => congrArg (fun g => g x) h)

/-- Rotation of the cycle. -/
def rot (m : ℕ) (k : Fin (m + 2)) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.addRight k
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_addRight, cycleGraph_adj, add_sub_add_right_eq_sub]

/-- Reflection of the cycle. -/
def refl (m : ℕ) (k : Fin (m + 2)) : cycleGraph (m + 2) ≃g cycleGraph (m + 2) where
  toEquiv := Equiv.subLeft k
  map_rel_iff' := by
    intro a b
    simp only [Equiv.subLeft_apply, cycleGraph_adj, sub_sub_sub_cancel_left]
    tauto

open Fin.CommRing in
lemma cycle_aut (m : ℕ) (hm : 2 ≤ m) :
    2 * (m + 2) ≤ Nat.card (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) := by
  let F : Fin (m + 2) × Bool → (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) :=
    fun p => if p.2 then rot m p.1 else refl m p.1
  have h2 : (2 : Fin (m + 2)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hF : Function.Injective F := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ h
    have h0 := congrArg (fun e : cycleGraph (m + 2) ≃g cycleGraph (m + 2) => e 0) h
    have h1 := congrArg (fun e : cycleGraph (m + 2) ≃g cycleGraph (m + 2) => e 1) h
    cases b <;> cases b' <;> simp [F, rot, refl] at h0 h1
    · subst h0; rfl
    · subst h0; exact absurd (by linear_combination h1.symm) h2
    · subst h0; exact absurd (by linear_combination h1) h2
    · subst h0; rfl
  have := Nat.card_le_card_of_injective F hF
  simpa [Nat.card_prod, mul_comm] using this

variable {N : ℕ}

lemma fix_of_zero (σ : pathGraph N ≃g pathGraph N) (h0 : ∀ hN : 0 < N, σ ⟨0, hN⟩ = ⟨0, hN⟩) :
    ∀ i (hi : i < N), (σ ⟨i, hi⟩).val = i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _ | i
    · rw [h0 hi]
    · have hadj : (pathGraph N).Adj (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) :=
        σ.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl))
      rw [pathGraph_adj, ih i (by omega)] at hadj
      rcases hadj with h | h
      · exact h.symm
      · rcases i with _ | i
        · omega
        · have e : σ ⟨i + 1 + 1, hi⟩ = σ ⟨i, by omega⟩ := Fin.ext (by rw [ih i (by omega) (by omega)]; omega)
          have := congrArg Fin.val (σ.injective e)
          simp at this
          omega

lemma zero_mem (σ : pathGraph N ≃g pathGraph N) (hN : 0 < N) :
    (σ ⟨0, hN⟩).val = 0 ∨ (σ ⟨0, hN⟩).val = N - 1 := by
  by_contra hc
  push Not at hc
  set j := (σ ⟨0, hN⟩).val with hj
  have hjN : j < N := (σ ⟨0, hN⟩).isLt
  have key : ∀ t : Fin N, (pathGraph N).Adj (σ ⟨0, hN⟩) t → (σ.symm t).val = 1 := by
    intro t ht
    have := σ.symm.map_adj_iff.mpr ht
    rw [RelIso.symm_apply_apply, pathGraph_adj] at this
    simp at this
    omega
  have ha := key ⟨j - 1, by omega⟩ (pathGraph_adj.mpr (by simp only; omega))
  have hb := key ⟨j + 1, by omega⟩ (pathGraph_adj.mpr (by simp only; omega))
  have := congrArg Fin.val (σ.symm.injective (Fin.ext (ha.trans hb.symm)))
  simp at this

lemma eq_of_zero (σ τ : pathGraph N ≃g pathGraph N) (h : ∀ hN : 0 < N, σ ⟨0, hN⟩ = τ ⟨0, hN⟩) :
    σ = τ := by
  have := fix_of_zero (σ.trans τ.symm) (fun hN => by
    simp only [RelIso.trans_apply]; rw [h hN, RelIso.symm_apply_apply])
  ext ⟨i, hi⟩
  have hi' := this i hi
  simp only [RelIso.trans_apply] at hi'
  have : τ.symm (σ ⟨i, hi⟩) = ⟨i, hi⟩ := Fin.ext hi'
  have := congrArg τ this
  rw [RelIso.apply_symm_apply] at this
  exact congrArg Fin.val this

lemma path_aut : Nat.card (pathGraph N ≃g pathGraph N) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (pathGraph 0 ≃g pathGraph 0) :=
      ⟨fun σ τ => eq_of_zero σ τ (fun h => absurd h (lt_irrefl 0))⟩
    have := Finite.card_le_one_iff_subsingleton.mpr this
    omega
  let F : (pathGraph N ≃g pathGraph N) → Bool := fun σ => decide ((σ ⟨0, hN⟩).val = 0)
  have hF : Function.Injective F := by
    intro σ τ h
    apply eq_of_zero
    intro hN'
    apply Fin.ext
    have hσ := zero_mem σ hN
    have hτ := zero_mem τ hN
    simp only [F] at h
    by_cases a : (σ ⟨0, hN⟩).val = 0 <;> by_cases b : (τ ⟨0, hN⟩).val = 0 <;> simp_all
  simpa using Nat.card_le_card_of_injective F hF

lemma path_le_cycle (m : ℕ) {a b : Fin (m + 2)} (h : (pathGraph (m + 2)).Adj a b) :
    (cycleGraph (m + 2)).Adj a b := by
  rw [pathGraph_adj] at h
  rw [cycleGraph_adj']
  rcases h with h | h
  · right; rw [Fin.coe_sub_iff_le.mpr (show a ≤ b from Fin.le_def.mpr (by omega))]; omega
  · left; rw [Fin.coe_sub_iff_le.mpr (show b ≤ a from Fin.le_def.mpr (by omega))]; omega

/-- The spanning path inside the cycle. -/
def pathInCycle (m : ℕ) : Copy (pathGraph (m + 2)) (cycleGraph (m + 2)) :=
  { toHom := { toFun := id, map_rel' := path_le_cycle m }
    injective' := Function.injective_id }

end EvenCycleRemark3Aux

open EvenCycleRemark3Aux in
theorem solution (l : ℕ) (hl : 2 ≤ l) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * l * G.copyCount (SimpleGraph.cycleGraph (2 * l)) ≤
      G.copyCount (SimpleGraph.pathGraph (2 * l)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, 2 * l = m + 2 := ⟨2 * l - 2, by omega⟩
  rw [hm]
  have hC := labelled_eq (T := cycleGraph (m + 2)) (A := G)
  have hP := labelled_eq (T := pathGraph (m + 2)) (A := G)
  have haut := cycle_aut m (by omega)
  have hpaut := path_aut (N := m + 2)
  have hle : G.labelledCopyCount (cycleGraph (m + 2)) ≤ G.labelledCopyCount (pathGraph (m + 2)) := by
    simp only [labelledCopyCount, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun f : Copy (cycleGraph (m + 2)) G => f.comp (pathInCycle m)) ?_
    intro f f' h
    ext x
    have := congrArg (fun g : Copy (pathGraph (m + 2)) G => g x) h
    simpa [pathInCycle] using this
  have h1 : 2 * (m + 2) * G.copyCount (cycleGraph (m + 2)) ≤
      2 * G.copyCount (pathGraph (m + 2)) :=
    calc _ ≤ Nat.card (cycleGraph (m + 2) ≃g cycleGraph (m + 2)) * G.copyCount (cycleGraph (m + 2)) :=
          Nat.mul_le_mul_right _ haut
      _ ≤ Nat.card (pathGraph (m + 2) ≃g pathGraph (m + 2)) * G.copyCount (pathGraph (m + 2)) := by
          rw [← hC, ← hP]; exact hle
      _ ≤ _ := Nat.mul_le_mul_right _ hpaut
  nlinarith
