-- Prove2me | solution 1 for QGraphColl.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:49.669444+00:00
-- url     : https://prove2.me/submissions/bc32cdd2-9e9a-4098-8dff-43f54e6b0739

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace R9d9bRuntimeGram
variable {V : Type*} [Fintype V] [DecidableEq V]
private def nbr (G : SimpleGraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter fun w => G.Adj v w
private def marked (x : V → Bool) : Finset V := Finset.univ.filter fun v => x v = true
private def ell (G : SimpleGraph V) (S : Finset V) (u : V) : ℕ := (nbr G u ∩ S).card
private def cn (G : SimpleGraph V) (v w : V) : ℕ := (nbr G v ∩ nbr G w).card
private def psi (G : SimpleGraph V) (z : V → ℝ) (S : Finset V) : ℝ :=
  ∑ u, ((ell G S u : ℝ)) ^ 2 - 2 * ∑ v ∈ S, z v
private def chi (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0
private def adj (G : SimpleGraph V) (u v : V) : ℝ := by
  classical exact if G.Adj u v then 1 else 0

private theorem card_filter_real (p : V → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) = ∑ v, if p v then 1 else 0 := by
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, apply_ite, Nat.cast_one, Nat.cast_zero]

private theorem ell_eq (G : SimpleGraph V) (S : Finset V) (u : V) :
    (ell G S u : ℝ) = ∑ v, adj G u v * chi S v := by
  classical
  have he : nbr G u ∩ S = Finset.univ.filter (fun v => G.Adj u v ∧ v ∈ S) := by
    ext v
    simp [nbr]
  rw [ell, he, card_filter_real]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : G.Adj u v <;> by_cases hs : v ∈ S <;> simp [adj, chi, ha, hs]

private theorem cn_eq (G : SimpleGraph V) (v w : V) :
    (cn G v w : ℝ) = ∑ u, adj G u v * adj G u w := by
  classical
  have he : nbr G v ∩ nbr G w = Finset.univ.filter (fun u => G.Adj u v ∧ G.Adj u w) := by
    ext u
    simp [nbr, G.adj_comm]
  rw [cn, he, card_filter_real]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hv : G.Adj u v <;> by_cases hw : G.Adj u w <;> simp [adj, hv, hw]

private theorem sum_chi (z : V → ℝ) (S : Finset V) :
    (∑ v ∈ S, z v) = ∑ v, z v * chi S v := by
  classical
  calc
    _ = ∑ v ∈ S, z v * chi S v := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [chi, hv]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by simp [chi, hv])

private theorem chi_marked (x : V → Bool) (v : V) :
    chi (marked x) v = if x v = true then 1 else 0 := by
  simp [chi, marked]

private theorem gram_identity (A : V → V → ℝ) (f g : V → ℝ) :
    (∑ u, (∑ v, A u v * f v) * (∑ w, A u w * g w)) =
      ∑ v, (∑ w, (∑ u, A u v * A u w) * g w) * f v := by
  calc
    _ = ∑ u, ∑ v, ∑ w, (A u v * f v) * (A u w * g w) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ v, ∑ w, ∑ u, (A u v * f v) * (A u w * g w) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v hv
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw
      apply Finset.sum_congr rfl
      intro u hu
      ring

private theorem quadratic_gap (A : V → V → ℝ) (f g z : V → ℝ)
    (h : (∑ u, (∑ v, A u v * f v) ^ 2) - 2 * (∑ v, z v * f v) ≤
      (∑ u, (∑ v, A u v * g v) ^ 2) - 2 * (∑ v, z v * g v)) :
    (∑ u, ((∑ v, A u v * f v) - (∑ v, A u v * g v)) ^ 2) ≤
      2 * ∑ v, (z v - ∑ w, (∑ u, A u v * A u w) * g w) * (f v - g v) := by
  let F := fun u => ∑ v, A u v * f v
  let H := fun u => ∑ v, A u v * g v
  let B := fun v => ∑ w, (∑ u, A u v * A u w) * g w
  have hc : (∑ u, F u * H u) = ∑ v, B v * f v := gram_identity A f g
  have hh : (∑ u, H u ^ 2) = ∑ v, B v * g v := by
    simpa only [pow_two] using gram_identity A g g
  have heL : (∑ u, (F u - H u) ^ 2) =
      (∑ u, F u ^ 2) - 2 * (∑ u, F u * H u) + (∑ u, H u ^ 2) := by
    calc
      _ = ∑ u, (F u ^ 2 - 2 * (F u * H u) + H u ^ 2) := by
        apply Finset.sum_congr rfl
        intro u hu
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have heR : (∑ v, (z v - B v) * (f v - g v)) =
      (∑ v, z v * f v) - (∑ v, z v * g v) -
        ((∑ v, B v * f v) - (∑ v, B v * g v)) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  change (∑ u, F u ^ 2) - 2 * (∑ v, z v * f v) ≤
      (∑ u, H u ^ 2) - 2 * (∑ v, z v * g v) at h
  change (∑ u, (F u - H u) ^ 2) ≤ 2 * (∑ v, (z v - B v) * (f v - g v))
  linarith

end R9d9bRuntimeGram
open R9d9bRuntimeGram

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (x : V → Bool) (z : V → ℝ) (S : Finset V) (h : psi G z S ≤ psi G z (marked x)) :
    (∑ u, ((ell G S u : ℝ) - (ell G (marked x) u : ℝ)) ^ 2) ≤
      2 * ∑ v, (z v - ∑ w, (cn G v w : ℝ) * (if x w = true then 1 else 0)) *
        ((if v ∈ S then 1 else 0) - (if x v = true then 1 else 0)) := by
  classical
  have h' := h
  unfold psi at h'
  rw [sum_chi z S, sum_chi z (marked x)] at h'
  simp only [ell_eq] at h'
  have hg := quadratic_gap (adj G) (chi S) (chi (marked x)) z h'
  simp only [← ell_eq, ← cn_eq] at hg
  simp only [chi_marked] at hg
  simpa only [chi] using hg

#print axioms solution
