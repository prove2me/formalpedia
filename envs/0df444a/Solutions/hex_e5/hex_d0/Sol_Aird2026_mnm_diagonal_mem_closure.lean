-- Prove2me | solution 1 for Aird2026.mnm_diagonal_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:32:10.147807+00:00
-- url     : https://prove2.me/submissions/3ff1617c-6314-423d-a610-aed2aa982c4a

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

namespace C2

def dgl {n m : ℕ} (i0 : Fin n) (d : ZMod m) : Matrix (Fin n) (Fin n) (ZMod m) :=
  diagonal (Function.update (fun _ => (1 : ZMod m)) i0 d)

lemma dgl_mul {n m : ℕ} (i0 : Fin n) (d e : ZMod m) : dgl i0 (d * e) = dgl i0 d * dgl i0 e := by
  unfold dgl
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : i = i0 <;> simp [Function.update, h]

lemma dgl_one {n m : ℕ} (i0 : Fin n) : dgl i0 (1 : ZMod m) = 1 := by
  unfold dgl
  simp

lemma dgl_unit {n m : ℕ} (i0 : Fin n) (u : (ZMod m)ˣ) : IsUnit (dgl i0 (u : ZMod m)) := by
  rw [isUnit_iff_isUnit_det]
  unfold dgl
  rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i0)]
  simp

lemma dgl_perm {n m : ℕ} (i0 i : Fin n) (d : ZMod m) :
    dgl i d = (Equiv.swap i0 i).permMatrix (ZMod m) * dgl i0 d *
      (Equiv.swap i0 i).permMatrix (ZMod m) := by
  ext a b
  simp only [dgl, Equiv.Perm.permMatrix, mul_apply, diagonal_apply]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Finset.sum_ite_eq, mul_ite, ite_mul]
  rw [Finset.sum_eq_single (Equiv.swap i0 i a)]
  · simp only [Equiv.swap_apply_self, ite_true]
    by_cases hab : a = b
    · subst hab
      simp only [Function.update_apply, Equiv.swap_apply_def, if_true]
      split_ifs <;> simp_all
    · rw [if_neg hab, if_neg]
      intro h
      apply hab
      have := congrArg (Equiv.swap i0 i) h
      simpa using this
  · intro x _ hx
    have : ¬ (Equiv.swap i0 i a = x) := fun h => hx h.symm
    simp [this]
  · simp

lemma perm_unit {n m : ℕ} (i0 i : Fin n) : IsUnit ((Equiv.swap i0 i).permMatrix (ZMod m)) := by
  rw [isUnit_iff_isUnit_det, det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i0 i)) with h | h <;> simp [h]

lemma diag_step {n m : ℕ} (d : Fin n → ZMod m) (a : Fin n) (s : Finset (Fin n)) (ha : a ∉ s) :
    (diagonal (fun j => if j ∈ insert a s then d j else 1) : Matrix (Fin n) (Fin n) (ZMod m)) =
      dgl a (d a) * diagonal (fun j => if j ∈ s then d j else 1) := by
  unfold dgl
  rw [diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j = a
  · subst h; simp [ha]
  · simp [Function.update, h]

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (d : Fin n → ZMod m) :
    (Matrix.diagonal d : Aird2026.Mnm n m) ∈ Submonoid.closure (Set.range (Units.val : Aird2026.GLnm n m → Aird2026.Mnm n m) ∪
      ((fun p : ℕ => (Matrix.diagonal (fun i : Fin n => if i.val = 0 then (p : ZMod m) else 1) : Aird2026.Mnm n m)) '' (m.primeFactors : Set ℕ))) := by
  set M := Submonoid.closure (Set.range (Units.val : Aird2026.GLnm n m → Aird2026.Mnm n m) ∪
      ((fun p : ℕ => (Matrix.diagonal (fun i : Fin n => if i.val = 0 then (p : ZMod m) else 1) : Aird2026.Mnm n m)) '' (m.primeFactors : Set ℕ))) with hM
  haveI : NeZero m := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  have hunit : ∀ A : Matrix (Fin n) (Fin n) (ZMod m), IsUnit A → A ∈ M := by
    intro A hA
    obtain ⟨u, rfl⟩ := hA
    exact Submonoid.subset_closure (Or.inl ⟨u, rfl⟩)
  let N : Submonoid (ZMod m) :=
    { carrier := {x | dgl z x ∈ M}
      mul_mem' := by
        intro a b ha hb
        show dgl z (a * b) ∈ M
        rw [dgl_mul]; exact M.mul_mem ha hb
      one_mem' := by
        show dgl z (1 : ZMod m) ∈ M
        rw [dgl_one]; exact M.one_mem }
  have hNu : ∀ u : (ZMod m)ˣ, (u : ZMod m) ∈ N := fun u => hunit _ (dgl_unit z u)
  have hNp : ∀ p : ℕ, p.Prime → ((p : ℕ) : ZMod m) ∈ N := by
    intro p hp
    by_cases hd : p ∣ m
    · have hpm : p ∈ m.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hd, by omega⟩
      apply Submonoid.subset_closure
      refine Or.inr ⟨p, hpm, ?_⟩
      show diagonal _ = dgl z _
      unfold dgl
      congr 1
      funext i
      by_cases h : i = z
      · subst h; simp [z]
      · have : i.val ≠ 0 := fun h0 => h (Fin.ext (by simpa [z] using h0))
        simp [Function.update, h, this]
    · have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
      exact hNu (ZMod.unitOfCoprime p hc)
  have hall : ∀ k : ℕ, k ≠ 0 → (k : ZMod m) ∈ N := by
    intro k
    induction k using induction_on_primes with
    | zero => intro h; exact absurd rfl h
    | one => intro _; simpa using N.one_mem
    | prime_mul p a hp ih =>
      intro h
      have ha : a ≠ 0 := fun h0 => h (by simp [h0])
      push_cast
      exact N.mul_mem (hNp p hp) (ih ha)
  have hx : ∀ x : ZMod m, x ∈ N := by
    intro x
    have hxe : x = ((x.val : ℕ) : ZMod m) := (ZMod.natCast_zmod_val x).symm
    by_cases h0 : x.val = 0
    · have : x = ((m : ℕ) : ZMod m) := by rw [hxe, h0]; simp
      rw [this]
      exact hall m (by omega)
    · rw [hxe]; exact hall _ h0
  have hdg : ∀ (i : Fin n) (x : ZMod m), dgl i x ∈ M := by
    intro i x
    rw [dgl_perm z i]
    exact M.mul_mem (M.mul_mem (hunit _ (perm_unit z i)) (hx x)) (hunit _ (perm_unit z i))
  have key : ∀ s : Finset (Fin n), (diagonal (fun j => if j ∈ s then d j else 1) : Matrix (Fin n) (Fin n) (ZMod m)) ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using M.one_mem
    | insert a s ha ih => rw [diag_step d a s ha]; exact M.mul_mem (hdg _ _) ih
  simpa using key Finset.univ

end C2

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) (d : Fin n → ZMod m) :
    (Matrix.diagonal d : Aird2026.Mnm n m) ∈ Submonoid.closure (Set.range (Units.val : Aird2026.GLnm n m → Aird2026.Mnm n m) ∪
      ((fun p : ℕ => (Matrix.diagonal (fun i : Fin n => if i.val = 0 then (p : ZMod m) else 1) : Aird2026.Mnm n m)) '' (m.primeFactors : Set ℕ))) :=
  C2.main n m hn hm d
