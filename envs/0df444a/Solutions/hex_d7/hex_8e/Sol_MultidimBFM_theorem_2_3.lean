-- Prove2me | solution 1 for MultidimBFM.theorem_2_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:10.922818+00:00
-- url     : https://prove2.me/submissions/c5dc8540-51b9-4a04-9eca-bcce4f35c4c4

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism
open MultidimBFM
open Finset

theorem solution {k : ℕ} {A : Type*} (C : Fin k → Set (A → ℝ))
    (hCnn : ∀ i, ∀ ci ∈ C i, ∀ a, 0 ≤ ci a) (α : Fin k → ℝ) (hα : ∀ i, 0 < α i) (β : A → ℝ)
    (f : (Fin k → A → ℝ) → A)
    (hf : ∀ c : Fin k → A → ℝ, (∀ i, c i ∈ C i) → ∀ a,
      ∑ i, α i * c i (f c) + β (f c) ≤ ∑ i, α i * c i a + β a)
    (h : Fin k → (Fin k → A → ℝ) → ℝ)
    (hh : ∀ i (c c' : Fin k → A → ℝ), (∀ j, j ≠ i → c j = c' j) → h i c = h i c') :
    (∀ c : Fin k → A → ℝ, (∀ i, c i ∈ C i) → ∀ i, ∀ ci' ∈ C i,
      (-(1 / α i) * (∑ ℓ ∈ univ.erase i, α ℓ * (Function.update c i ci') ℓ
            (f (Function.update c i ci')) + β (f (Function.update c i ci'))) +
          h i (Function.update c i ci')) - c i (f (Function.update c i ci')) ≤
        (-(1 / α i) * (∑ ℓ ∈ univ.erase i, α ℓ * c ℓ (f c) + β (f c)) + h i c) - c i (f c)) ∧
    (∀ {n m : ℕ} (owner : Fin n → Fin m) (CB : Fin m → Set (CostFn n)),
      IsCostClass owner CB → ∀ (αB : Fin m → ℝ), (∀ i, 0 < αB i) →
      ∀ (βB : Finset (Fin n) → ℝ) (fB : Profile n m → Finset (Fin n)),
      (∀ c, InClass CB c → ∀ S,
        ∑ i, αB i * c i (fB c) + βB (fB c) ≤ ∑ i, αB i * c i S + βB S) →
      let M : DetMech n m :=
        ⟨fB, fun c i => -(1 / αB i) * (∑ ℓ ∈ univ.erase i, αB ℓ * c ℓ (fB c) + βB (fB c)) +
          (1 / αB i) * fmin ((univ \ G owner i).powerset)
            (fun S => ∑ ℓ ∈ univ.erase i, αB ℓ * c ℓ S + βB S)⟩
      M.IsIR owner CB ∧ M.IsNPT owner CB) := by
  classical
  constructor
  · intro c hc i ci' _
    let d := Function.update c i ci'
    have hoff (j) (hj : j ≠ i) : d j = c j := Function.update_of_ne hj _ _
    have he : (∑ j ∈ univ.erase i, α j * d j (f d)) =
        ∑ j ∈ univ.erase i, α j * c j (f d) := by
      apply sum_congr rfl
      intro j hj
      rw [hoff j (mem_erase.mp hj).1]
    rw [hh i d c hoff, he]
    have hmin := hf c hc (f d)
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add univ (fun j => α j * c j (f d)) (mem_univ i)] at hmin
    have ha := hα i
    field_simp
    linarith
  · intro n m owner CB hCB a ha b fB hfB
    let F (i : Fin m) := (univ \ G owner i).powerset
    let other (c : Profile n m) (i : Fin m) (S : Finset (Fin n)) :=
      ∑ j ∈ univ.erase i, a j * c j S + b S
    have bounds (c : Profile n m) (hc : InClass CB c) (i : Fin m) :
        other c i (fB c) + a i * c i (fB c ∩ G owner i) ≤ fmin (F i) (other c i) := by
      have hne : (F i).Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
      rw [fmin, dif_pos hne]
      apply le_inf'
      intro S hS
      have hdis : S ∩ G owner i = ∅ := by
        ext e
        simp only [mem_inter, notMem_empty, iff_false]
        exact fun h => (mem_sdiff.mp (mem_powerset.mp hS h.1)).2 h.2
      have hcost := hCB i _ (hc i)
      have hzero : c i S = 0 := by rw [hcost.1 S, hdis, hcost.2.1]
      have hmin := hfB c hc S
      rw [← sum_erase_add _ _ (mem_univ i),
        ← sum_erase_add univ (fun j => a j * c j S) (mem_univ i), hzero,
        hcost.1 (fB c)] at hmin
      unfold other
      linarith
    constructor
    · intro c hc i
      change 0 ≤ -(1 / a i) * other c i (fB c) + (1 / a i) * fmin (F i) (other c i) -
        c i (fB c ∩ G owner i)
      have hai := ha i
      field_simp
      linarith [bounds c hc i]
    · intro c hc i hdis
      change -(1 / a i) * other c i (fB c) + (1 / a i) * fmin (F i) (other c i) = 0
      have hm : fB c ∈ F i := by
        apply mem_powerset.mpr
        intro e he
        refine mem_sdiff.mpr ⟨mem_univ _, fun hg => ?_⟩
        have h := mem_inter.mpr ⟨he, hg⟩
        rw [hdis] at h
        exact notMem_empty _ h
      have hle : fmin (F i) (other c i) ≤ other c i (fB c) := by
        rw [fmin, dif_pos (show (F i).Nonempty from ⟨_, hm⟩)]
        exact inf'_le _ hm
      have hge := bounds c hc i
      rw [hdis, (hCB i _ (hc i)).2.1, mul_zero, add_zero] at hge
      rw [le_antisymm hle hge, neg_mul, neg_add_cancel]
