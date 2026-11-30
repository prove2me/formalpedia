-- Prove2me | solution 1 for FactorialHypergraph.logProd_upper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:01:54.941156+00:00
-- url     : https://prove2.me/submissions/87f9373b-6c35-42cd-aa49-f9a1355b581a

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE
import Theorems.hex_bb.hex_32.Thm_FactorialHypergraph_smoothSet_subset
import Theorems.hex_84.hex_f3.Thm_FactorialHypergraph_fq_ne_zero
import Theorems.hex_aa.hex_0d.Thm_FactorialHypergraph_rootCount_le_two
import Theorems.hex_80.hex_15.Thm_FactorialHypergraph_sum_factorization_le
import Theorems.hex_60.hex_b1.Thm_FactorialHypergraph_sum_factorization_five_le
import Theorems.hex_00.hex_7b.Thm_FactorialHypergraph_log_eq_sum_factorization
import Theorems.hex_93.hex_9c.Thm_FactorialHypergraph_primeFactors_fq_subset
import Theorems.hex_ec.hex_93.Thm_FactorialHypergraph_natLog_mul_log_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {C : ℝ}
    (hC : ∀ N : ℕ, 2 ≤ N →
      ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1) ≤ Real.log N + C)
    {N : ℕ} (hN : 4 ≤ N) (hlog : 1 ≤ Real.log N)
    (hpi : ((primesLE N).card : ℝ) ≤ 2 * (N : ℝ) / Real.log N) :
    ∑ i ∈ smoothSet N, Real.log (fq i) ≤ (N : ℝ) * Real.log N + (C + 16) * N := by
  classical
  set E : Finset ℕ := smoothSet N with hEdef
  have hEsub : E ⊆ Finset.Icc 1 N := smoothSet_subset N
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hlogpos : (0 : ℝ) < Real.log N := by linarith
  have hEcard : (E.card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_le_card hEsub
    rw [Nat.card_Icc] at h1
    have h2 : E.card ≤ N := by omega
    exact_mod_cast h2
  -- Step 1: decompose the logarithms over the primes `≤ N`
  have hsplit : ∑ i ∈ E, Real.log (fq i)
      = ∑ p ∈ primesLE N, ((∑ i ∈ E, (fq i).factorization p : ℕ) : ℝ) * Real.log p := by
    have h1 : ∀ i ∈ E, Real.log (fq i)
        = ∑ p ∈ primesLE N, (((fq i).factorization p : ℕ) : ℝ) * Real.log p := by
      intro i hi
      exact log_eq_sum_factorization (fq_ne_zero i) (fun p hp => (mem_primesLE.mp hp).2)
        (primeFactors_fq_subset hi)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_mul]
    push_cast
    ring
  -- Step 2: the pointwise bound for each prime
  have hpt : ∀ p ∈ primesLE N,
      ((∑ i ∈ E, (fq i).factorization p : ℕ) : ℝ) * Real.log p
        ≤ (rootCount p : ℝ) * (N : ℝ) * Real.log p / ((p : ℝ) - 1) + 6 * Real.log N
          + (if p = 5 then 4 * (N : ℝ) else 0) := by
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
    have hp2 : (2 : ℕ) ≤ p := hpp.two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by linarith)
    have hrho : (0 : ℝ) ≤ (rootCount p : ℝ) := by positivity
    have hterm1 : (0 : ℝ) ≤ (rootCount p : ℝ) * (N : ℝ) * Real.log p / ((p : ℝ) - 1) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    by_cases hp5 : p = 5
    · subst hp5
      have hS : (∑ i ∈ E, (fq i).factorization 5) ≤ E.card := sum_factorization_five_le E
      have hSR : ((∑ i ∈ E, (fq i).factorization 5 : ℕ) : ℝ) ≤ (N : ℝ) :=
        le_trans (by exact_mod_cast hS) hEcard
      have hlog5' : Real.log ((5 : ℕ) : ℝ) ≤ 4 := by
        have h := Real.log_le_sub_one_of_pos (x := (((5 : ℕ) : ℝ))) (by norm_num)
        norm_num at h ⊢
        linarith
      have hlog5nn : (0 : ℝ) ≤ Real.log ((5 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hmul : ((∑ i ∈ E, (fq i).factorization 5 : ℕ) : ℝ) * Real.log ((5 : ℕ) : ℝ)
          ≤ (N : ℝ) * 4 :=
        mul_le_mul hSR hlog5' hlog5nn (by positivity)
      have hif : (if (5 : ℕ) = 5 then 4 * (N : ℝ) else 0) = 4 * (N : ℝ) := by norm_num
      rw [hif]
      refine le_trans hmul ?_
      have h6 : (6 : ℝ) ≤ 6 * Real.log N := by linarith
      linarith [hterm1, h6]
    · have hS : (∑ i ∈ E, (fq i).factorization p)
          ≤ rootCount p * (N / (p - 1) + Nat.log p (fq N)) :=
        sum_factorization_le hpp hp5 N E hEsub
      have hdiv : (((N / (p - 1) : ℕ)) : ℝ) ≤ (N : ℝ) / ((p : ℝ) - 1) := by
        have h1 : (((N / (p - 1) : ℕ)) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
        have h2 : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
          have h1p : (1 : ℕ) ≤ p := by omega
          push_cast [Nat.cast_sub h1p]
          ring_nf
        rwa [h2] at h1
      have hSR : ((∑ i ∈ E, (fq i).factorization p : ℕ) : ℝ)
          ≤ (rootCount p : ℝ) * ((N : ℝ) / ((p : ℝ) - 1) + ((Nat.log p (fq N) : ℕ) : ℝ)) := by
        have h1 : ((∑ i ∈ E, (fq i).factorization p : ℕ) : ℝ)
            ≤ ((rootCount p * (N / (p - 1) + Nat.log p (fq N)) : ℕ) : ℝ) := by
          exact_mod_cast hS
        refine le_trans h1 ?_
        push_cast
        have : (0 : ℝ) ≤ (rootCount p : ℝ) := hrho
        nlinarith [hdiv]
      have hAlog := natLog_mul_log_le (p := p) hpp hN
      have hrho2 : (rootCount p : ℝ) ≤ 2 := by exact_mod_cast rootCount_le_two hpp
      have hexp : ((∑ i ∈ E, (fq i).factorization p : ℕ) : ℝ) * Real.log p
          ≤ (rootCount p : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) * Real.log p
            + (rootCount p : ℝ) * (((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p) := by
        have := mul_le_mul_of_nonneg_right hSR hlogp
        nlinarith [this]
      have hsecond : (rootCount p : ℝ) * (((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p)
          ≤ 6 * Real.log N := by
        have h0 : (0 : ℝ) ≤ ((Nat.log p (fq N) : ℕ) : ℝ) * Real.log p := by positivity
        nlinarith [hAlog, hrho2, hrho]
      have hfirst : (rootCount p : ℝ) * ((N : ℝ) / ((p : ℝ) - 1)) * Real.log p
          = (rootCount p : ℝ) * (N : ℝ) * Real.log p / ((p : ℝ) - 1) := by
        field_simp
      simp only [if_neg hp5]
      linarith [hexp, hsecond, hfirst ▸ hexp]
  -- Step 3: sum the pointwise bounds
  have hsum := Finset.sum_le_sum hpt
  rw [← hsplit] at hsum
  refine le_trans hsum ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ p ∈ primesLE N, (rootCount p : ℝ) * (N : ℝ) * Real.log p / ((p : ℝ) - 1)
      ≤ (N : ℝ) * (Real.log N + C) := by
    have hrw : ∀ p ∈ primesLE N,
        (rootCount p : ℝ) * (N : ℝ) * Real.log p / ((p : ℝ) - 1)
          = (N : ℝ) * ((rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1)) := by
      intro p _
      field_simp
    rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hC N (by omega)) (le_of_lt hNpos)
  have hB : ∑ _p ∈ primesLE N, 6 * Real.log N ≤ 12 * (N : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((primesLE N).card : ℝ) * (6 * Real.log N)
        ≤ (2 * (N : ℝ) / Real.log N) * (6 * Real.log N) := by
      refine mul_le_mul_of_nonneg_right hpi (by positivity)
    have h2 : (2 * (N : ℝ) / Real.log N) * (6 * Real.log N) = 12 * (N : ℝ) := by
      field_simp
      ring
    linarith
  have hD : ∑ p ∈ primesLE N, (if p = 5 then 4 * (N : ℝ) else 0) ≤ 4 * (N : ℝ) := by
    rw [Finset.sum_ite_eq' (primesLE N) 5 (fun _ => 4 * (N : ℝ))]
    split_ifs with h
    · exact le_refl _
    · positivity
  nlinarith [hA, hB, hD]
end FactorialHypergraph
