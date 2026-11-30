-- Prove2me | solution 1 for ThreeSumFuture.interpolation_stencil_downset_rank
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T20:23:15.002066+00:00
-- url     : https://prove2.me/submissions/f056c25a-421a-422e-b283-cb8c19d65b8e

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

set_option maxHeartbeats 1000000

theorem solution {I E K : Type} [Fintype I] [DecidableEq I] [DecidableEq E] [Field K]
    (point : E → I → K) (queries below : Finset (I → ℕ))
    (stencil : (I → ℕ) → Finset E) (coeff : (I → ℕ) → E → K)
    (hbelow : ∀ r ∈ below, ∃ q ∈ queries, ∀ i, r i ≤ q i)
    (hexact : ∀ q ∈ queries, ∀ a : I → ℕ, (∑ i, a i) ≤ ∑ i, q i →
      (∑ e ∈ stencil q, coeff q e * ∏ i, point e i ^ a i) = if a = q then 1 else 0) :
    below.card ≤ (queries.biUnion stencil).card := by
  classical
  let nodes := queries.biUnion stencil
  let degree (a : I → ℕ) : ℕ := ∑ i, a i
  let value (e : E) (a : I → ℕ) : K := ∏ i, point e i ^ a i
  let q (r : below) := Classical.choose (hbelow r.val r.property)
  have hq (r : below) : q r ∈ queries ∧ ∀ i, r.val i ≤ q r i :=
    Classical.choose_spec (hbelow r.val r.property)
  let diff (r : below) (i : I) : ℕ := q r i - r.val i
  let W (r : below) (e : nodes) : K :=
    if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val (diff r) else 0
  have basis (r s : below) (hdegree : degree s.val ≤ degree r.val) :
      (∑ e : nodes, W r e * value e.val s.val) = if s = r then 1 else 0 := by
    let shifted (i : I) := s.val i + diff r i
    have hsum : degree (diff r) + degree r.val = degree (q r) := by
      unfold degree
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact Nat.sub_add_cancel ((hq r).2 i)
    have hshift : degree shifted = degree s.val + degree (diff r) := by
      simp only [degree, shifted, Finset.sum_add_distrib]
    have hdegree' : degree shifted ≤ degree (q r) := by omega
    have hpow (e : E) : value e (diff r) * value e s.val = value e shifted := by
      unfold value
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [shifted, pow_add]
      rw [mul_comm]
    have hdetect : shifted = q r ↔ s = r := by
      constructor
      · intro hs
        apply Subtype.ext
        funext i
        have hi := congrFun hs i
        change s.val i + (q r i - r.val i) = q r i at hi
        have hqri := (hq r).2 i
        omega
      · intro hs
        subst s
        funext i
        change r.val i + (q r i - r.val i) = q r i
        exact Nat.add_sub_of_le ((hq r).2 i)
    have hinc : stencil (q r) ⊆ nodes :=
      fun e he => Finset.mem_biUnion.mpr ⟨q r, (hq r).1, he⟩
    calc
      (∑ e : nodes, W r e * value e.val s.val) =
        ∑ e : nodes, if e.val ∈ stencil (q r) then coeff (q r) e.val * value e.val shifted else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          dsimp [W]
          split_ifs with he
          · rw [mul_assoc, hpow]
          · rw [zero_mul]
      _ = ∑ e ∈ nodes, if e ∈ stencil (q r) then coeff (q r) e * value e shifted else 0 := by
          exact Finset.sum_coe_sort nodes (fun e => if e ∈ stencil (q r) then coeff (q r) e * value e shifted else (0 : K))
      _ = ∑ e ∈ stencil (q r), coeff (q r) e * value e shifted := by
          rw [← Finset.sum_filter]
          congr 1
          ext e
          exact ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨hinc h, h⟩⟩
      _ = if s = r then 1 else 0 := by
          have h := hexact (q r) (hq r).1 shifted hdegree'
          simpa only [value, hdetect] using h
  have hindependent : LinearIndependent K W := by
    apply linearIndependent_iff'.mpr
    intro xs g heq r hr
    by_contra hn
    let support := xs.filter fun i => g i ≠ 0
    have hne : support.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, hn⟩⟩
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image support (fun i => degree i.val) hne
    have hsin := (Finset.mem_filter.mp hs).1
    have hsne := (Finset.mem_filter.mp hs).2
    have hcol (e : nodes) : (∑ i ∈ xs, g i * W i e) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun heq e
    have hsum : (∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val) = 0 := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
    have hone (i : below) (hi : i ∈ xs) :
        g i * (∑ e : nodes, W i e * value e.val s.val) = if i = s then g s else 0 := by
      by_cases hg : g i = 0
      · have hins : i ≠ s := fun hh => hsne (hh ▸ hg)
        simp [hg, hins]
      · rw [basis i s (hmin i (Finset.mem_filter.mpr ⟨hi, hg⟩))]
        by_cases his : i = s
        · subst i
          simp
        · simp [his, Ne.symm his]
    apply hsne
    calc
      g s = ∑ i ∈ xs, if i = s then g s else 0 := by simp [hsin]
      _ = ∑ i ∈ xs, g i * ∑ e : nodes, W i e * value e.val s.val := by
        exact Finset.sum_congr rfl (fun i hi => (hone i hi).symm)
      _ = 0 := hsum
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, nodes] using
    hindependent.fintype_card_le_finrank

