-- Prove2me | solution 1 for Kyprianou.Ch06.finiteReversalExtremumIndices
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:24:48.774118+00:00
-- url     : https://prove2.me/submissions/349468b1-0c55-418f-a6d0-a732f565ded4

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
open Set
set_option autoImplicit false

/-- Finite time reversal exchanges the first maximum with the last
minimum and the last maximum with the first minimum. -/
theorem solution (S : Nat → Real) (n : Nat) :
    let T : Nat → Real := fun j => S n - S (n-j)
    let I := {j : Nat | j ≤ n ∧ S j = sSup (S '' {i : Nat | i ≤ n})}
    let J := {j : Nat | j ≤ n ∧ T j = sInf (T '' {i : Nat | i ≤ n})}
    sInf I ≤ n ∧ sSup I ≤ n ∧ sInf J ≤ n ∧ sSup J ≤ n ∧
      sSup J = n - sInf I ∧ sInf J = n - sSup I := by
  dsimp only
  let R := {j : Nat | j ≤ n}
  let T (j : Nat) := S n - S (n-j)
  let H := sSup (S '' R)
  let L := sInf (T '' R)
  let I := {j : Nat | j ≤ n ∧ S j = H}
  let J := {j : Nat | j ≤ n ∧ T j = L}
  have hR : R.Finite := Set.finite_le_nat _
  have hRne : R.Nonempty := ⟨0,Nat.zero_le _⟩
  have hSfin : (S '' R).Finite := hR.image _
  have hTfin : (T '' R).Finite := hR.image _
  have hHmem : H ∈ S '' R := (hRne.image S).csSup_mem hSfin
  have hLmem : L ∈ T '' R := (hRne.image T).csInf_mem hTfin
  have hI : I.Nonempty := by
    obtain ⟨k,hk,he⟩ := hHmem
    exact ⟨k,hk,he⟩
  have hJ : J.Nonempty := by
    obtain ⟨k,hk,he⟩ := hLmem
    exact ⟨k,hk,he⟩
  have hIf : I.Finite := hR.subset (fun _ h => h.1)
  have hJf : J.Finite := hR.subset (fun _ h => h.1)
  have hImin := hI.csInf_mem hIf
  have hImax := hI.csSup_mem hIf
  have hJmin := hJ.csInf_mem hJf
  have hJmax := hJ.csSup_mem hJf
  have hmax (j : Nat) (hj : j ≤ n) : S j ≤ H :=
    le_csSup hSfin.bddAbove ⟨j,hj,rfl⟩
  have he : L = S n-H := by
    apply le_antisymm
    · obtain ⟨k,hk,heq⟩ := hHmem
      have hmem : T (n-k) ∈ T '' R := ⟨n-k,show n-k ≤ n from Nat.sub_le _ _,rfl⟩
      have hh := csInf_le hTfin.bddBelow hmem
      have hk' : k ≤ n := hk
      dsimp [T] at hh
      rw [show n-(n-k)=k by omega,heq] at hh
      exact hh
    · apply le_csInf (hRne.image T)
      rintro _ ⟨j,hj,rfl⟩
      have hh := hmax (n-j) (by omega)
      dsimp [T]
      linarith
  have hCorr (j : Nat) (hj : j ≤ n) : j ∈ J ↔ n-j ∈ I := by
    change (j ≤ n ∧ S n-S (n-j) = L) ↔ (n-j ≤ n ∧ S (n-j) = H)
    rw [he]
    constructor
    · intro h
      exact ⟨by omega,by linarith [h.2]⟩
    · intro h
      exact ⟨hj,by rw [h.2]⟩
  have h1 : n-sInf I ∈ J := by
    apply (hCorr _ (by omega)).mpr
    rwa [show n-(n-sInf I)=sInf I by have := hImin.1; omega]
  have h2 : n-sSup I ∈ J := by
    apply (hCorr _ (by omega)).mpr
    rwa [show n-(n-sSup I)=sSup I by have := hImax.1; omega]
  have h3 : n-sSup J ∈ I := (hCorr _ hJmax.1).mp hJmax
  have h4 : n-sInf J ∈ I := (hCorr _ hJmin.1).mp hJmin
  change sInf I ≤ n ∧ sSup I ≤ n ∧ sInf J ≤ n ∧ sSup J ≤ n ∧ sSup J = n-sInf I ∧ sInf J = n-sSup I
  refine ⟨hImin.1,hImax.1,hJmin.1,hJmax.1,?_,?_⟩
  · have hi : sInf I ≤ n := hImin.1
    have hj : sSup J ≤ n := hJmax.1
    have ha := le_csSup hJf.bddAbove h1
    have hb := csInf_le hIf.bddBelow h3
    omega
  · have hi : sSup I ≤ n := hImax.1
    have hj : sInf J ≤ n := hJmin.1
    have ha := csInf_le hJf.bddBelow h2
    have hb := le_csSup hIf.bddAbove h4
    omega
