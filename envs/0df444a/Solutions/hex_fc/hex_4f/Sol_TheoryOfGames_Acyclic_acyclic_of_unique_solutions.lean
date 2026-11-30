-- Prove2me | solution 1 for TheoryOfGames.Acyclic.acyclic_of_unique_solutions
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:54:53.332704+00:00
-- url     : https://prove2.me/submissions/dfa587dd-ba4f-4ae5-87a7-95dbee7b7722

import Mathlib
import Definitions.hex_ca.hex_ea.Def_TheoryOfGames_Acyclic_Solution
import Definitions.hex_98.hex_1f.Def_TheoryOfGames_Acyclic_Acyclicity

/-!
Informal proof. Suppose `S` is not acyclic and take a cycle `x 0, …, x m = x 0` of minimal
length `m ≥ 1`. Extend it periodically: `z k = x (k % m)`, so `S (z (k+1)) (z k)` for all `k`.
Minimality makes the cycle chordless: if `S (z j) (z k)` with `z j ≠ z (k+1)`, walking from
`z j` along the cycle to `z k` and back by the chord is a cycle of length `< m`.
Let `E = range z ⊆ D`. For `U ⊆ E`, the only possible dominator of `z k` in `U` is `z (k+1)`,
so "no element of `U` dominates `z k`" iff `z (k+1) ∉ U`. Hence `U ⊆ E` is a solution in `E`
iff `z k ∈ U ↔ z (k+1) ∉ U` for all `k`. If `V` is the unique solution in `E`, then `E \ V`
satisfies the same alternation, so it is a solution too, hence `E \ V = V`; but
`z 0 ∈ E` lies in exactly one of them. Contradiction. (No parity argument is needed.)
-/

open TheoryOfGames.Acyclic

section
universe u_1

theorem solution {α : Type u_1} (D : Set α) (S : α → α → Prop)
    (h : ∀ E : Set α, E ⊆ D → ∃! V : Set α, IsSolution E S V) :
    IsAcyclic D S := by
  classical
  by_contra hne
  have hex : ∃ m, 1 ≤ m ∧ ¬ CycleCondition D S m := by
    simp only [IsAcyclic, not_forall] at hne
    obtain ⟨m, hm, hc⟩ := hne
    exact ⟨m, hm, hc⟩
  obtain ⟨hm1, hcyc⟩ := Nat.find_spec hex
  have hmin : ∀ L, 1 ≤ L → L < Nat.find hex → CycleCondition D S L := fun L h1 hL => by
    by_contra hc
    exact Nat.find_min hex hL ⟨h1, hc⟩
  set m := Nat.find hex with hmdef
  have hcyc' : ∃ x : ℕ → α, (∀ i < m, x i ∈ D) ∧ x m = x 0 ∧ ∀ i < m, S (x (i + 1)) (x i) := by
    by_contra hno
    exact hcyc fun x hxD hxm hall => hno ⟨x, hxD, hxm, hall⟩
  obtain ⟨x, hxD, hxm, hS⟩ := hcyc'
  have hm0 : 0 < m := hm1
  set z : ℕ → α := fun k => x (k % m) with hzdef
  have hzD : ∀ k, z k ∈ D := fun k => hxD _ (Nat.mod_lt _ hm0)
  have hzmod : ∀ a, z (a % m) = z a := fun a => by simp only [hzdef, Nat.mod_mod]
  have hzadd : ∀ a, z (a + m) = z a := fun a => by simp only [hzdef, Nat.add_mod_right]
  have hzsucc : ∀ a, z (a % m + 1) = z (a + 1) := fun a => by
    simp only [hzdef, Nat.mod_add_mod]
  have hzS : ∀ k, S (z (k + 1)) (z k) := by
    intro k
    rw [← hzsucc, ← hzmod k]
    have hr : k % m < m := Nat.mod_lt _ hm0
    rcases Nat.lt_or_ge (k % m + 1) m with hlt | hge
    · have := hS (k % m) hr
      simpa only [hzdef, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hr] using this
    · have heq : k % m + 1 = m := by omega
      have := hS (k % m) hr
      rw [heq, hxm] at this
      simpa only [hzdef, heq, Nat.mod_self, Nat.mod_eq_of_lt hr] using this
  -- a chord `z (j+t) → z j` with `t + 1 < m` closes a shorter cycle
  have hshort : ∀ j t, t + 1 < m → S (z j) (z (j + t)) → False := by
    intro j t ht hjt
    have hc := hmin (t + 1) (by omega) ht
    apply hc (fun i => z (j + i % (t + 1))) (fun i _ => hzD _)
      (by simp only [Nat.mod_self, Nat.zero_mod])
    intro i hi
    rcases Nat.lt_or_ge (i + 1) (t + 1) with hlt | hge
    · simp only [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hi]
      exact hzS (j + i)
    · have hit : i = t := by omega
      subst hit
      simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hi]
      exact hjt
  have hchord : ∀ j k, S (z j) (z k) → z j = z (k + 1) := by
    intro j k hjk
    by_contra hne
    rw [← hzmod j, ← hzmod k] at hjk
    rw [← hzmod j, ← hzsucc k] at hne
    have hj : j % m < m := Nat.mod_lt _ hm0
    have hk : k % m < m := Nat.mod_lt _ hm0
    rcases le_or_gt (j % m) (k % m) with hle | hlt
    · by_cases hend : j % m = 0 ∧ k % m + 1 = m
      · apply hne
        rw [hend.2, hend.1, ← hzmod m, Nat.mod_self]
      · refine hshort (j % m) (k % m - j % m) (by omega) ?_
        rwa [show j % m + (k % m - j % m) = k % m by omega]
    · by_cases hnext : j % m = k % m + 1
      · exact hne (by rw [hnext])
      · refine hshort (j % m) (k % m + m - j % m) (by omega) ?_
        rwa [show j % m + (k % m + m - j % m) = k % m + m by omega, hzadd]
  set E : Set α := Set.range z with hEdef
  have hED : E ⊆ D := by
    rintro _ ⟨k, rfl⟩
    exact hzD k
  have hzE : ∀ k, z k ∈ E := fun k => ⟨k, rfl⟩
  have key : ∀ U : Set α, U ⊆ E → ∀ k, (∀ y ∈ U, ¬ S y (z k)) ↔ z (k + 1) ∉ U := by
    intro U hU k
    constructor
    · intro hall hin
      exact hall _ hin (hzS k)
    · intro hnot y hy hSy
      obtain ⟨j, rfl⟩ := hU hy
      exact hnot (hchord j k hSy ▸ hy)
  obtain ⟨V, hV, huniq⟩ := h E hED
  have hVE : V ⊆ E := by
    intro y hy
    rw [hV] at hy
    exact hy.1
  have hVmem : ∀ k, z k ∈ V ↔ z (k + 1) ∉ V := by
    intro k
    have : z k ∈ V ↔ z k ∈ E ∧ ∀ y ∈ V, ¬ S y (z k) := by
      conv_lhs => rw [hV]
      rfl
    rw [this, key V hVE k]
    exact ⟨fun h => h.2, fun h => ⟨hzE k, h⟩⟩
  have hW : IsSolution E S (E \ V) := by
    ext y
    show y ∈ E \ V ↔ y ∈ E ∧ ∀ x ∈ E \ V, ¬ S x y
    constructor
    · rintro ⟨hyE, hyV⟩
      obtain ⟨k, rfl⟩ := hyE
      refine ⟨hzE k, ?_⟩
      rw [key (E \ V) Set.sdiff_subset k]
      rintro ⟨_, h2⟩
      exact hyV ((hVmem k).2 h2)
    · rintro ⟨hyE, hall⟩
      obtain ⟨k, rfl⟩ := hyE
      rw [key (E \ V) Set.sdiff_subset k] at hall
      refine ⟨hzE k, ?_⟩
      rw [hVmem k]
      intro h2
      exact hall ⟨hzE _, h2⟩
  have hWV : E \ V = V := huniq _ hW
  have h0 : z 0 ∈ V ↔ z 0 ∈ E \ V := by rw [hWV]
  by_cases hz : z 0 ∈ V
  · exact (h0.1 hz).2 hz
  · exact hz (h0.2 ⟨hzE 0, hz⟩)

end
