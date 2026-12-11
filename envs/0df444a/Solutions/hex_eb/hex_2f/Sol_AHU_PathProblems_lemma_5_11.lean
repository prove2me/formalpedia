-- Prove2me | solution 1 for AHU.PathProblems.lemma_5_11
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:07:50.16981+00:00
-- url     : https://prove2.me/submissions/3a45ff8f-8e41-424b-8536-a2ac3cd5aeb7

import Mathlib
import Definitions.hex_7a.hex_bd.Def_AHU_PathProblems_ClosedSemiring
import Definitions.hex_e1.hex_be.Def_AHU_PathProblems_MatrixCSum
import Definitions.hex_0c.hex_4c.Def_AHU_PathProblems_DiPath
import Definitions.hex_ad.hex_ee.Def_AHU_PathProblems_PathCost

set_option autoImplicit false

open Matrix

namespace AHU.PathProblems

universe u

variable {S : Type u} [Semiring S] [CountableSum S]

theorem csum_unique (hS : IsClosedSemiring S) {ι : Type} [Countable ι] [Unique ι] (f : ι → S) :
    csum f = f default := by
  have : Fintype ι := Fintype.ofFinite _
  rw [hS.csum_fintype]
  simp

theorem csum_isEmpty (hS : IsClosedSemiring S) {ι : Type} [Countable ι] [IsEmpty ι] (f : ι → S) :
    csum f = 0 := by
  have : Fintype ι := Fintype.ofFinite _
  rw [hS.csum_fintype]
  simp

/-- Front-step equiv (fixed first vertex `t` with edge `i → t`). -/
def frontEquiv {n : ℕ} (E : Fin n → Fin n → Prop) {i j t : Fin n} {k : ℕ} (ht : E i t) :
    {p : List (Fin n) // IsPathFrom E t j p ∧ p.length = k}
      ≃ {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} where
  toFun q := ⟨q.1, ⟨ht, q.2.1⟩, q.2.2⟩
  invFun p := ⟨p.1, p.2.1.2, p.2.2⟩
  left_inv q := rfl
  right_inv p := rfl

/-- Cons decomposition of length-`k+1` paths. -/
def consEquiv {n : ℕ} (E : Fin n → Fin n → Prop) (i j : Fin n) (k : ℕ) :
    {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = k + 1}
      ≃ Σ t : Fin n, {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} where
  toFun p := by
    obtain ⟨p, hp, hlen⟩ := p
    cases p with
    | nil => simp at hlen
    | cons t rest => exact ⟨t, ⟨rest, hp, by simpa using hlen⟩⟩
  invFun p := by
    obtain ⟨t, q, hq, hlen⟩ := p
    exact ⟨t :: q, hq, by simp [hlen]⟩
  left_inv p := by
    obtain ⟨p, hp, hlen⟩ := p
    cases p with
    | nil => simp at hlen
    | cons t rest => rfl
  right_inv p := by
    obtain ⟨t, q, hq, hlen⟩ := p
    rfl

/-- DiPath ≃ Σ k, length-`k` paths. -/
def lengthEquiv {n : ℕ} (E : Fin n → Fin n → Prop) (i j : Fin n) :
    DiPath E i j ≃ Σ k : ℕ, {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = k} where
  toFun p := ⟨p.1.length, ⟨p.1, p.2, rfl⟩⟩
  invFun p := ⟨p.2.1, p.2.2.1⟩
  left_inv p := rfl
  right_inv p := by
    obtain ⟨k, q, hq, hlen⟩ := p
    subst hlen
    rfl

theorem csum_equiv (hS : IsClosedSemiring S) {ι κ : Type} [Countable ι] [Countable κ]
    (e : ι ≃ κ) (f : κ → S) :
    csum (fun a => f (e a)) = csum f :=
  hS.csum_comp_surjective f e e.surjective

/-- Entry of `A^k` is the csum over length-`k` paths. -/
theorem pow_entry (hS : IsClosedSemiring S) {n : ℕ}
    (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S)
    (hl : ∀ i j, ¬ E i j → l i j = 0) :
    ∀ (k : ℕ) (i j : Fin n),
      ((labelMatrix l) ^ k) i j
        = csum (fun p : {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = k} =>
            pathLabel l i p.1) := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij
      have hU : Unique {p : List (Fin n) // IsPathFrom E i i p ∧ p.length = 0} := by
        refine ⟨⟨⟨[], rfl, rfl⟩⟩, ?_⟩
        rintro ⟨p, hp, hlen⟩
        cases p with
        | nil => rfl
        | cons a t => simp at hlen
      haveI := hU
      rw [csum_unique hS _]
      have hval : (default : {p : List (Fin n) // IsPathFrom E i i p ∧ p.length = 0}).1 = [] := by
        have h1 : (⟨[], rfl, rfl⟩ : {p : List (Fin n) // IsPathFrom E i i p ∧ p.length = 0}) = default :=
          Unique.eq_default _
        rw [← h1]
      rw [hval]
      simp [pathLabel]
    · have hE : IsEmpty {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = 0} := by
        refine ⟨?_⟩
        rintro ⟨p, hp, hlen⟩
        cases p with
        | nil => exact hij hp
        | cons a t => simp at hlen
      haveI := hE
      rw [csum_isEmpty hS _]
      simp [hij]
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    -- front-step term for each intermediate vertex t
    have hfront : ∀ t : Fin n,
        (labelMatrix l) i t * ((labelMatrix l) ^ k) t j
          = csum (fun p : {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} =>
              pathLabel l i (t :: p.1)) := by
      intro t
      rw [ih t j]
      by_cases ht : E i t
      · rw [hS.mul_csum]
        rw [← csum_equiv hS (frontEquiv E ht) (fun p : {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} =>
            pathLabel l i (t :: p.1))]
        congr 1
      · have h0 : labelMatrix l i t = 0 := hl i t ht
        rw [h0, zero_mul]
        have hE : IsEmpty {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} := by
          refine ⟨?_⟩
          rintro ⟨p, hp, hlen⟩
          exact ht hp.1
        haveI := hE
        rw [csum_isEmpty hS _]
    rw [Finset.sum_congr rfl (fun t _ => hfront t)]
    -- ∑ t, csum (front t) = csum over Σ t, front t
    rw [← hS.csum_fintype (fun t : Fin n =>
      csum (fun p : {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} =>
        pathLabel l i (t :: p.1)))]
    rw [← hS.csum_sigma (f := fun p : Σ t : Fin n, {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} => pathLabel l i (p.1 :: p.2.1))]
    rw [← csum_equiv hS (consEquiv E i j k) (fun p : Σ t : Fin n, {p : List (Fin n) // IsPathFrom E i j (t :: p) ∧ p.length = k} =>
        pathLabel l i (p.1 :: p.2.1))]
    congr 1
    funext p
    obtain ⟨p, hp, hlen⟩ := p
    cases p with
    | nil => simp at hlen
    | cons t rest => rfl

theorem lemma_5_11 {S : Type u} [Semiring S] [CountableSum S] (hS : IsClosedSemiring S)
    {n : ℕ} (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S)
    (hl : ∀ i j, ¬ E i j → l i j = 0) (i j : Fin n) :
    cstar (labelMatrix l) i j = pathCost E l i j := by
  show csum (fun k : ℕ => ((labelMatrix l) ^ k) i j) = pathCost E l i j
  have hcong : (fun k : ℕ => ((labelMatrix l) ^ k) i j)
      = fun k : ℕ => csum (fun p : {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = k} => pathLabel l i p.1) :=
    funext fun k => pow_entry hS E l hl k i j
  rw [hcong]
  rw [← hS.csum_sigma (f := fun p : Σ k : ℕ, {p : List (Fin n) // IsPathFrom E i j p ∧ p.length = k} => pathLabel l i p.2.1)]
  rw [pathCost, ← csum_equiv hS (lengthEquiv E i j).symm (fun p : DiPath E i j => pathLabel l i p.1)]
  congr 1

end AHU.PathProblems

universe u

theorem solution {S : Type u} [Semiring S] [AHU.PathProblems.CountableSum S]
    (hS : AHU.PathProblems.IsClosedSemiring S)
    {n : ℕ} (E : Fin n → Fin n → Prop) (l : Fin n → Fin n → S)
    (hl : ∀ i j, ¬ E i j → l i j = 0) (i j : Fin n) :
    AHU.PathProblems.cstar (AHU.PathProblems.labelMatrix l) i j
      = AHU.PathProblems.pathCost E l i j :=
  AHU.PathProblems.lemma_5_11 hS E l hl i j
