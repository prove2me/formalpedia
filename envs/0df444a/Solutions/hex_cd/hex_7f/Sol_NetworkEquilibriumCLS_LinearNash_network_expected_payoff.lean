-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.network_expected_payoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:58:36.306436+00:00
-- url     : https://prove2.me/submissions/36db23e0-0110-4dab-8f6e-ddfe5d8ff74a

import Mathlib
import Definitions.hex_52.hex_d8.Def_NetworkEquilibriumCLS_LinearNash_Games

open Finset NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.ECAux

theorem sum_prod_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (σ : ∀ i, S i → ℝ) (h : ∀ i, S i → ℝ) :
    ∑ s : (∀ i, S i), (∏ i, σ i (s i)) * ∏ i, h i (s i) =
      ∏ i, ∑ a, σ i a * h i a := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Expectation of a product of indicator-type factors over a set `T` of players. -/
theorem sum_prod_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (σ : ∀ i, S i → ℝ) (hσ : ∀ i, ∑ a, σ i a = 1) (T : Finset ι) (f : ∀ i, S i → ℝ) :
    ∑ s : (∀ i, S i), (∏ i, σ i (s i)) * ∏ i ∈ T, f i (s i) =
      ∏ i ∈ T, ∑ a, σ i a * f i a := by
  have h1 : ∀ s : (∀ i, S i), ∏ i ∈ T, f i (s i) = ∏ i, (if i ∈ T then f i (s i) else 1) := by
    intro s; rw [Fintype.prod_ite_mem]
  simp_rw [h1]
  rw [sum_prod_eq σ (fun i a => if i ∈ T then f i a else 1)]
  rw [← Fintype.prod_ite_mem T (fun i => ∑ a, σ i a * f i a)]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · simp [hσ i]

end NetworkEquilibriumCLS.LinearNash.ECAux

open NetworkEquilibriumCLS.LinearNash.ECAux in
theorem solution (G : Network) (σ : ∀ i, PathAction G i → ℝ) (hσ : AGT.IsMixedProfile σ)
    (i : Fin G.players) :
    AGT.expectedPayoff (networkPayoff G) σ i =
      -∑ P : PathAction G i, σ i P * ∑ e ∈ P.val, (G.alpha e : ℝ) *
        (1 + ∑ j ∈ univ.erase i, ∑ Q : PathAction G j, if e ∈ Q.val then σ j Q else 0) := by
  classical
  have hs : ∀ j, ∑ a, σ j a = 1 := fun j => (hσ j).2
  -- indicator of an edge in a path action
  set ind : ∀ j, Fin G.edges → PathAction G j → ℝ := fun j e Q => if e ∈ Q.val then 1 else 0
    with hind
  -- path cost as a double sum of products of indicators
  have hcost : ∀ s : (∀ j, PathAction G j), pathCost G s i =
      ∑ e, (G.alpha e : ℝ) * ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), ind k e (s k) := by
    intro s
    unfold pathCost edgeLoad
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun e => e ∈ (s i).val)]
    have hz : ∑ e ∈ univ.filter (fun e => e ∉ (s i).val), (G.alpha e : ℝ) *
        ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), ind k e (s k) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      simp only [mem_filter, mem_univ, true_and] at he
      have : ∀ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), ind k e (s k) = 0 := by
        intro j
        exact Finset.prod_eq_zero (Finset.mem_insert_self i _) (by simp [hind, he])
      simp [this]
    rw [hz, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp [hind, he]
    · rw [Finset.prod_pair hij]; simp [hind, he]
  have hpair : ∀ e j, ∑ s : (∀ k, PathAction G k), (∏ k, σ k (s k)) *
      ∏ k ∈ ({i, j} : Finset (Fin G.players)), ind k e (s k) =
      ∏ k ∈ ({i, j} : Finset (Fin G.players)), ∑ a, σ k a * ind k e a :=
    fun e j => sum_prod_mem σ hs _ _
  unfold AGT.expectedPayoff networkPayoff AGT.profileProb
  simp_rw [hcost]
  -- exchange sums
  have : ∑ s : (∀ k, PathAction G k), (∏ k, σ k (s k)) *
      -(∑ e, (G.alpha e : ℝ) * ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), ind k e (s k)) =
      -∑ e, (G.alpha e : ℝ) * ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)),
        ∑ a, σ k a * ind k e a := by
    simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hpair e j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  congr 1
  -- marginal form
  have hmarg : ∀ k e, ∑ a, σ k a * ind k e a = ∑ Q : PathAction G k, if e ∈ Q.val then σ k Q else 0 := by
    intro k e; refine Finset.sum_congr rfl fun Q _ => ?_; simp [hind]
  simp_rw [hmarg]
  set μ : ∀ k, Fin G.edges → ℝ := fun k e => ∑ Q : PathAction G k, if e ∈ Q.val then σ k Q else 0
    with hμ
  have hsplit : ∀ e, ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), μ k e =
      μ i e * (1 + ∑ j ∈ univ.erase i, μ j e) := by
    intro e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.prod_singleton]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.prod_pair (Finset.ne_of_mem_erase hj).symm]
  change ∑ e, (G.alpha e : ℝ) * ∑ j, ∏ k ∈ ({i, j} : Finset (Fin G.players)), μ k e = _
  simp_rw [hsplit]
  have hR : ∀ P : PathAction G i, σ i P * ∑ e ∈ P.val, (G.alpha e : ℝ) * (1 + ∑ j ∈ univ.erase i, μ j e) =
      ∑ e, (if e ∈ P.val then σ i P else 0) * ((G.alpha e : ℝ) * (1 + ∑ j ∈ univ.erase i, μ j e)) := by
    intro P
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (fun e => e ∈ P.val)]
    rw [Finset.sum_eq_zero (s := univ.filter (fun e => e ∉ P.val)) (fun e he => by
      simp only [mem_filter, mem_univ, true_and] at he; simp [he]), add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun e he => ?_
    simp [he]
  change _ = ∑ P : PathAction G i, σ i P * ∑ e ∈ P.val, (G.alpha e : ℝ) * (1 + ∑ j ∈ univ.erase i, μ j e)
  simp_rw [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_mul, hμ]
  ring
