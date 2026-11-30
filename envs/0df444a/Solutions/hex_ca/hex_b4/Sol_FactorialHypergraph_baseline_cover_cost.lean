-- Prove2me | solution 1 for FactorialHypergraph.baseline_cover_cost
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:26:26.625391+00:00
-- url     : https://prove2.me/submissions/ac0e325f-79d6-453b-93fa-cae2546ba3e6

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_6c.hex_65.Thm_FactorialHypergraph_exists_prime_assignment
import Theorems.hex_13.hex_a9.Thm_FactorialHypergraph_exists_cover_from_data
import Theorems.hex_5f.hex_a1.Thm_FactorialHypergraph_RainbowCover_log_modulus_eq_weight
import Theorems.hex_63.hex_ae.Thm_FactorialHypergraph_kappa_le_of_cover
import Theorems.hex_ef.hex_70.Thm_FactorialHypergraph_mem_primesIn
import Theorems.hex_aa.hex_6f.Thm_FactorialHypergraph_prime_supply
import Theorems.hex_99.hex_a4.Thm_FactorialHypergraph_two_mul_cube_le_factorial


set_option autoImplicit true
open FactorialHypergraph
open Finset
set_option maxHeartbeats 1000000
namespace FactorialHypergraph
theorem _root_.solution :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      kappa L ≤ ((L : ℝ) - 1) * Real.log (21 * (L : ℝ) * Real.log L) := by
  classical
  obtain ⟨L₃, hsupply⟩ := prime_supply
  refine ⟨max L₃ 11, ?_⟩
  intro L hL
  have hL₃ : L₃ ≤ L := le_trans (le_max_left _ _) hL
  have hL11 : 11 ≤ L := le_trans (le_max_right _ _) hL
  have hL11R : (11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL11
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlogone : (1 : ℝ) ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ (L : ℝ) := le_trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num)))
      hL11R
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlogpos : (0 : ℝ) < Real.log L := by linarith
  have hlogle : Real.log L ≤ (L : ℝ) := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hfacbig : 2 * L ^ 3 ≤ L.factorial := two_mul_cube_le_factorial (by omega)
  -- the whole vertex set is covered by individual primes
  set U : Finset ℕ :=
    (V L) \ ((∅ : Finset ℕ).biUnion (fun i => ({i, i + 2} : Finset ℕ))) with hUdef
  have hUV : U = V L := by simp [hUdef]
  have hUcard : U.card = L - 1 := by rw [hUV]; simp [V, Nat.card_Icc]
  have hUle : U.card ≤ L := by omega
  obtain ⟨r, hrinj, hrmem⟩ :=
    exists_prime_assignment U (∅ : Finset ℕ) (hsupply L hL₃) (by simp) hUle
  have hrbound : ∀ k ∈ U, (r k : ℝ) ≤ 21 * (L : ℝ) * Real.log L := by
    intro k hk
    obtain ⟨hmem, -⟩ := hrmem k hk
    rw [mem_primesIn] at hmem
    have hle : (r k : ℝ) ≤ ((⌈20 * (L : ℝ) * Real.log L⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast hmem.1.2
    have hceil2 : ((⌈20 * (L : ℝ) * Real.log L⌉₊ : ℕ) : ℝ) < 20 * (L : ℝ) * Real.log L + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hone : (1 : ℝ) ≤ (L : ℝ) * Real.log L := by nlinarith
    linarith
  have hrfac : ∀ k ∈ U, (r k).Prime ∧ L < r k ∧ r k < L.factorial := by
    intro k hk
    obtain ⟨hmem, -⟩ := hrmem k hk
    rw [mem_primesIn] at hmem
    refine ⟨hmem.2, hmem.1.1, ?_⟩
    have h1 : (r k : ℝ) ≤ 21 * (L : ℝ) * Real.log L := hrbound k hk
    have hA : (L : ℝ) * Real.log L ≤ (L : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hlogle hLpos.le
    have hB : 21 * ((L : ℝ) * (L : ℝ)) < 2 * (L : ℝ) ^ 3 := by nlinarith [hL11R, hLpos]
    have h2 : (r k : ℝ) < 2 * (L : ℝ) ^ 3 := by nlinarith [h1, hA, hB]
    have h3 : r k < 2 * L ^ 3 := by exact_mod_cast h2
    omega
  obtain ⟨C, hCw⟩ :=
    exists_cover_from_data (∅ : Finset ℕ) (fun _ => 0) U r (by simp) (by simp) hUdef
      hrfac hrinj (by simp)
  have hsum : ∑ k ∈ U, Real.log (r k)
      ≤ (U.card : ℝ) * Real.log (21 * (L : ℝ) * Real.log L) := by
    have hpt : ∀ k ∈ U, Real.log (r k) ≤ Real.log (21 * (L : ℝ) * Real.log L) := by
      intro k hk
      have hrpos : (0 : ℝ) < (r k : ℝ) := by
        have := (hrfac k hk).1.pos
        exact_mod_cast this
      exact Real.log_le_log hrpos (hrbound k hk)
    have := Finset.sum_le_card_nsmul U (fun k => Real.log (r k))
      (Real.log (21 * (L : ℝ) * Real.log L)) hpt
    simpa [nsmul_eq_mul] using this
  have hcardR : ((U.card : ℕ) : ℝ) = (L : ℝ) - 1 := by
    have : (U.card : ℕ) + 1 = L := by omega
    have hc : ((U.card + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast this
    push_cast at hc
    linarith
  have hkappa : kappa L ≤ C.weight := by
    have := kappa_le_of_cover C
    rwa [C.log_modulus_eq_weight] at this
  rw [hCw] at hkappa
  simp only [Finset.sum_empty, zero_add] at hkappa
  rw [hcardR] at hsum
  linarith
end FactorialHypergraph
