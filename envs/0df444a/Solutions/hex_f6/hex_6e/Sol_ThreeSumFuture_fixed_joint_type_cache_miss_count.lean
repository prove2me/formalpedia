-- Prove2me | solution 1 for ThreeSumFuture.fixed_joint_type_cache_miss_count
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T20:23:10.906952+00:00
-- url     : https://prove2.me/submissions/1fcc3d7e-0776-4acd-bef9-9bcb2de598bc

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

open scoped BigOperators

theorem solution {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (q₀ : I → A) (p₀ : I → B)
    (queryWords : Finset (I → A)) (predecessorWords store : Finset (I → B))
    (hQuery : ∀ q, q ∈ queryWords ↔ ∀ a : A,
      (Finset.univ.filter fun i => q i = a).card = (Finset.univ.filter fun i => q₀ i = a).card)
    (hPred : ∀ p ∈ predecessorWords, ∀ b : B,
      (Finset.univ.filter fun i => p i = b).card = (Finset.univ.filter fun i => p₀ i = b).card)
    (edge : (I → A) → (I → B) → Prop) [DecidableRel edge]
    (hEdge : ∀ q p, edge q p ↔ ∀ ab : A × B,
      (Finset.univ.filter fun i => (q i, p i) = ab).card =
        (Finset.univ.filter fun i => (q₀ i, p₀ i) = ab).card) :
    (∑ q ∈ queryWords, ((predecessorWords \ store).filter fun p => edge q p).card) =
      (predecessorWords \ store).card * (queryWords.filter fun q => edge q p₀).card := by
  classical
  have histPerm {X : Type} [DecidableEq X] (e : I ≃ I) (w : I → X) (x : X) :
      (Finset.univ.filter fun i => w (e i) = x).card =
        (Finset.univ.filter fun i => w i = x).card := by
    apply Finset.card_bij' (fun i _ => e i) (fun j _ => e.symm j)
    · intro i hi
      simpa using hi
    · intro j hj
      simpa using hj
    · intro i _
      exact e.symm_apply_apply i
    · intro j _
      exact e.apply_symm_apply j
  have fixedDegree (p : I → B) (hp : p ∈ predecessorWords) :
      (queryWords.filter fun q => edge q p).card =
        (queryWords.filter fun q => edge q p₀).card := by
    have fibers (b : B) : {i : I // p i = b} ≃ {i : I // p₀ i = b} :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hPred p hp b)
    let e := Equiv.ofFiberEquiv fibers
    have he (i : I) : p₀ (e i) = p i := Equiv.ofFiberEquiv_map fibers i
    have he' (i : I) : p (e.symm i) = p₀ i := by simpa using (he (e.symm i)).symm
    have typePres (q : I → A) (g : I ≃ I) : (fun i => q (g i)) ∈ queryWords ↔ q ∈ queryWords := by
      rw [hQuery, hQuery]
      simp only [histPerm]
    have hpair (q : I → A) : edge (fun i => q (e.symm i)) p₀ ↔ edge q p := by
      rw [hEdge, hEdge]
      simp only [← he', ← histPerm e.symm (fun i => (q i, p i))]
    have hpair' (q : I → A) : edge (fun i => q (e i)) p ↔ edge q p₀ := by
      have hh := (hpair (fun i => q (e i))).symm
      simpa only [Equiv.apply_symm_apply] using hh
    apply Finset.card_bij' (fun q _ i => q (e.symm i)) (fun q _ i => q (e i))
    case hi =>
      intro q hq
      simpa only [Finset.mem_filter, typePres, hpair] using hq
    case hj =>
      intro q hq
      simpa only [Finset.mem_filter, typePres, hpair'] using hq
    case left_inv =>
      intro q _
      funext i
      exact congrArg q (e.symm_apply_apply i)
    case right_inv =>
      intro q _
      funext i
      exact congrArg q (e.apply_symm_apply i)
  calc
    _ = ∑ q ∈ queryWords, ∑ p ∈ predecessorWords \ store, if edge q p then (1 : ℕ) else 0 := by
      simp_rw [Finset.sum_boole, Nat.cast_id]
    _ = ∑ p ∈ predecessorWords \ store, ∑ q ∈ queryWords, if edge q p then (1 : ℕ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      simp_rw [Finset.sum_boole, Nat.cast_id]
      trans ∑ _p ∈ predecessorWords \ store, (queryWords.filter fun q => edge q p₀).card
      · apply Finset.sum_congr rfl
        intro p hp
        exact fixedDegree p (Finset.mem_sdiff.mp hp).1
      · simp


