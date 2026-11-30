-- Prove2me | solution 1 for IDPDilation.idp_of_column_map
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:53.831057+00:00
-- url     : https://prove2.me/submissions/97085e0e-0e91-4d85-b24e-a6ba84987d13

import Mathlib

open Matrix

namespace IDPDilation.C81Aux

theorem sub_sum {τ : Type} [DecidableEq τ] (a : τ → ℤ) :
    ∀ (S : Finset τ) (m : ℤ), (∀ j ∈ S, 0 ≤ a j) → 0 ≤ m → m ≤ ∑ j ∈ S, a j →
      ∃ z : τ → ℤ, (∀ j ∈ S, 0 ≤ z j ∧ z j ≤ a j) ∧ ∑ j ∈ S, z j = m := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro m _ hm0 hm
    simp at hm
    exact ⟨fun _ => 0, by simp, by simp; omega⟩
  | insert c S hc ih =>
    intro m ha hm0 hm
    rw [Finset.sum_insert hc] at hm
    have haS : ∀ j ∈ S, 0 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hac : 0 ≤ a c := ha c (Finset.mem_insert_self c S)
    by_cases hmS : m ≤ ∑ j ∈ S, a j
    · obtain ⟨z, hz1, hz2⟩ := ih m haS hm0 hmS
      refine ⟨Function.update z c 0, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp [hac]
        · have hne : j ≠ c := fun h => hc (h ▸ hj)
          simp [Function.update_of_ne hne, hz1 j hj]
      · rw [Finset.sum_insert hc]
        simp only [Function.update_self, zero_add]
        rw [← hz2]
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ c := fun h => hc (h ▸ hj)
        simp [Function.update_of_ne hne]
    · obtain ⟨z, hz1, hz2⟩ := ih (∑ j ∈ S, a j) haS (Finset.sum_nonneg haS) le_rfl
      refine ⟨Function.update z c (m - ∑ j ∈ S, a j), ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · simp only [Function.update_self]; constructor <;> omega
        · have hne : j ≠ c := fun h => hc (h ▸ hj)
          simp [Function.update_of_ne hne, hz1 j hj]
      · rw [Finset.sum_insert hc]
        simp only [Function.update_self]
        have : ∑ j ∈ S, Function.update z c (m - ∑ j ∈ S, a j) j = ∑ j ∈ S, z j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hne : j ≠ c := fun h => hc (h ▸ hj)
          simp [Function.update_of_ne hne]
        rw [this, hz2]; ring

theorem transport {τ : Type} [DecidableEq τ] (S : Finset τ) :
    ∀ (k : ℕ) (a : τ → ℤ) (p : Fin k → ℤ), (∀ j ∈ S, 0 ≤ a j) → (∀ l, 0 ≤ p l) →
      ∑ l, p l = ∑ j ∈ S, a j →
      ∃ y : Fin k → τ → ℤ, (∀ l, ∀ j ∈ S, 0 ≤ y l j) ∧ (∀ j ∈ S, ∑ l, y l j = a j) ∧
        (∀ l, ∑ j ∈ S, y l j = p l) := by
  intro k
  induction k with
  | zero =>
    intro a p ha _ hs
    simp at hs
    have hz : ∀ j ∈ S, a j = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).1 hs.symm
    refine ⟨fun l => l.elim0, fun l => l.elim0, ?_, fun l => l.elim0⟩
    intro j hj
    simp [hz j hj]
  | succ k ih =>
    intro a p ha hp hs
    rw [Fin.sum_univ_succ] at hs
    have hrest : 0 ≤ ∑ l : Fin k, p l.succ := Finset.sum_nonneg (fun l _ => hp l.succ)
    obtain ⟨z, hz1, hz2⟩ := sub_sum a S (p 0) ha (hp 0) (by omega)
    obtain ⟨y', hy1, hy2, hy3⟩ := ih (fun j => a j - z j) (fun l => p l.succ)
      (fun j hj => by have := hz1 j hj; show 0 ≤ a j - z j; omega) (fun l => hp l.succ)
      (by rw [Finset.sum_sub_distrib, hz2]; omega)
    refine ⟨Fin.cons z y', ?_, ?_, ?_⟩
    · intro l j hj
      cases l using Fin.cases with
      | zero => simpa using (hz1 j hj).1
      | succ l => simpa using hy1 l j hj
    · intro j hj
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hy2 j hj]; ring
    · intro l
      cases l using Fin.cases with
      | zero => simpa using hz2
      | succ l => simpa using hy3 l

theorem mulVec_agg {σ τ τ' : Type} [Fintype τ] [Fintype τ'] [DecidableEq τ']
    (Ahat : Matrix σ τ' ℤ) (φ : τ → τ') (z : τ → ℤ) :
    Ahat.submatrix id φ *ᵥ z =
      Ahat *ᵥ (fun c => ∑ j ∈ Finset.univ.filter (fun j => φ j = c), z j) := by
  ext i
  simp only [mulVec, dotProduct, submatrix_apply, id]
  rw [← Finset.sum_fiberwise Finset.univ φ (fun j => Ahat i (φ j) * z j)]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.1 hj).2]

theorem main {σ τ τ' : Type} [Fintype τ] [Fintype τ'] [DecidableEq τ']
    (Ahat : Matrix σ τ' ℤ) (φ : τ → τ') (M : ℕ) (b : σ → ℤ)
    (h : ∀ (k : ℕ) (xh : τ' → ℤ), 0 ≤ xh → Ahat *ᵥ xh = ((k * M : ℕ) : ℤ) • b →
      ∃ xs : Fin k → τ' → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat *ᵥ xs l = (M : ℤ) • b) ∧ ∑ l, xs l = xh)
    (k : ℕ) (x : τ → ℤ) (hx : 0 ≤ x) (hAx : Ahat.submatrix id φ *ᵥ x = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → τ → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat.submatrix id φ *ᵥ xs l = (M : ℤ) • b) ∧
      ∑ l, xs l = x := by
  classical
  set F : τ' → Finset τ := fun c => Finset.univ.filter (fun j => φ j = c) with hF
  set xh : τ' → ℤ := fun c => ∑ j ∈ F c, x j with hxh
  have hxh0 : 0 ≤ xh := fun c => Finset.sum_nonneg (fun j _ => hx j)
  have hAxh : Ahat *ᵥ xh = ((k * M : ℕ) : ℤ) • b := by
    rw [← hAx, mulVec_agg]
  obtain ⟨xt, hxt1, hxt2⟩ := h k xh hxh0 hAxh
  have hcol : ∀ c, ∑ l, xt l c = xh c := by
    intro c
    have := congrFun hxt2 c
    rw [Finset.sum_apply] at this
    exact this
  have hT : ∀ c, ∃ Y : Fin k → τ → ℤ, (∀ l, ∀ j ∈ F c, 0 ≤ Y l j) ∧
      (∀ j ∈ F c, ∑ l, Y l j = x j) ∧ (∀ l, ∑ j ∈ F c, Y l j = xt l c) := by
    intro c
    exact transport (F c) k x (fun l => xt l c) (fun j _ => hx j) (fun l => (hxt1 l).1 c)
      (hcol c)
  choose Y hY1 hY2 hY3 using hT
  have hmem : ∀ j, j ∈ F (φ j) := fun j => by simp [hF]
  refine ⟨fun l j => Y (φ j) l j, ?_, ?_⟩
  · intro l
    refine ⟨fun j => hY1 (φ j) l j (hmem j), ?_⟩
    rw [mulVec_agg]
    have : (fun c => ∑ j ∈ Finset.univ.filter (fun j => φ j = c), Y (φ j) l j) = xt l := by
      funext c
      rw [← hY3 c l]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.1 hj).2]
    rw [this]; exact (hxt1 l).2
  · funext j
    rw [Finset.sum_apply]
    exact hY2 (φ j) j (hmem j)

end IDPDilation.C81Aux

theorem solution {σ τ τ' : Type} [Fintype τ] [Fintype τ'] [DecidableEq τ']
    (Ahat : Matrix σ τ' ℤ) (φ : τ → τ') (M : ℕ) (b : σ → ℤ)
    (h : ∀ (k : ℕ) (xh : τ' → ℤ), 0 ≤ xh → Ahat *ᵥ xh = ((k * M : ℕ) : ℤ) • b →
      ∃ xs : Fin k → τ' → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat *ᵥ xs l = (M : ℤ) • b) ∧ ∑ l, xs l = xh)
    (k : ℕ) (x : τ → ℤ) (hx : 0 ≤ x) (hAx : Ahat.submatrix id φ *ᵥ x = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → τ → ℤ, (∀ l, 0 ≤ xs l ∧ Ahat.submatrix id φ *ᵥ xs l = (M : ℤ) • b) ∧
      ∑ l, xs l = x :=
  IDPDilation.C81Aux.main Ahat φ M b h k x hx hAx
