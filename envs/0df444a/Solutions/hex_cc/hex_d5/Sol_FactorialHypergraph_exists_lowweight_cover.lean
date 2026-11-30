-- Prove2me | solution 1 for FactorialHypergraph.exists_lowweight_cover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:50.842061+00:00
-- url     : https://prove2.me/submissions/f49d0e5a-8ad6-47f7-a14d-0fa11b978df9

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Theorems.hex_80.hex_0f.Thm_FactorialHypergraph_exists_good_indices
import Theorems.hex_05.hex_2a.Thm_FactorialHypergraph_exists_disjoint_pairs
import Theorems.hex_a4.hex_8b.Thm_FactorialHypergraph_card_complement_pairs
import Theorems.hex_6c.hex_65.Thm_FactorialHypergraph_exists_prime_assignment
import Theorems.hex_13.hex_a9.Thm_FactorialHypergraph_exists_cover_from_data
import Theorems.hex_b7.hex_36.Thm_FactorialHypergraph_log_threshold_bound
import Theorems.hex_ef.hex_70.Thm_FactorialHypergraph_mem_primesIn
import Theorems.hex_aa.hex_6f.Thm_FactorialHypergraph_prime_supply
import Theorems.hex_5c.hex_8f.Thm_FactorialHypergraph_sieve_corollary
import Theorems.hex_99.hex_a4.Thm_FactorialHypergraph_two_mul_cube_le_factorial


set_option autoImplicit true
open FactorialHypergraph
open Finset
set_option maxHeartbeats 1000000
namespace FactorialHypergraph
theorem _root_.solution (h : AnalyticInputs) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ C : RainbowCover L, C.weight ≤ (1 - δ) * L * Real.log L := by
  classical
  obtain ⟨α₀, hα0, hα1, Lsieve, hsieve⟩ := sieve_corollary h
  obtain ⟨L₂, hgood⟩ := exists_good_indices h hα0 hα1 ⟨Lsieve, hsieve⟩
  obtain ⟨L₃, hsupply⟩ := prime_supply
  refine ⟨α₀ / 100, by positivity, by linarith,
    max (max L₂ L₃) (max 11 ⌈Real.exp ((1840 / α₀) ^ 2)⌉₊), ?_⟩
  intro L hL
  have hL₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL₃ : L₃ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL11 : 11 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hceil : ⌈Real.exp ((1840 / α₀) ^ 2)⌉₊ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hexpL : Real.exp ((1840 / α₀) ^ 2) ≤ (L : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hLpos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexpL
  have hLone : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.one_le_of_lt hL11
  have hL11R : (11 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL11
  have hlogL : (1840 / α₀) ^ 2 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos _) hexpL
    rwa [Real.log_exp] at this
  have hthrpos : (0 : ℝ) < (1840 / α₀) ^ 2 := by positivity
  have hlogpos : (0 : ℝ) < Real.log L := lt_of_lt_of_le hthrpos hlogL
  have hlogone : (1 : ℝ) ≤ Real.log L := by
    have : (1 : ℝ) ≤ (1840 / α₀) ^ 2 := by
      have h1 : (1 : ℝ) ≤ 1840 / α₀ := by
        rw [le_div_iff₀ hα0]; linarith
      nlinarith
    linarith
  -- Step 1
  obtain ⟨S, q, hScard, hSprop⟩ := hgood L hL₂
  -- Step 2
  obtain ⟨I, hIS, hIcard, hqinj, hpairs⟩ :=
    exists_disjoint_pairs S q
      (fun i hi => ⟨(hSprop i hi).1, (hSprop i hi).2.1, (hSprop i hi).2.2.1,
        (hSprop i hi).2.2.2.1, (hSprop i hi).2.2.2.2.1⟩) (by omega)
  have hIprop : ∀ i ∈ I, 2 ≤ i ∧ i + 2 ≤ L ∧ (q i).Prime ∧ q i ∣ fq i ∧ L < q i ∧
      (q i : ℝ) < 2 * (L : ℝ) ^ (2 - α₀) := fun i hi => hSprop i (hIS hi)
  set U : Finset ℕ := (V L) \ (I.biUnion (fun i => ({i, i + 2} : Finset ℕ))) with hUdef
  have hcompl : U.card + 2 * I.card = L - 1 :=
    card_complement_pairs I (fun i hi => ⟨(hIprop i hi).1, (hIprop i hi).2.1⟩) hpairs
  have hcompl' : U.card + 2 * I.card + 1 = L := by omega
  have hIle : I.card ≤ L := by omega
  have hUle : U.card ≤ L := by omega
  -- Step 3
  obtain ⟨r, hrinj, hrmem⟩ :=
    exists_prime_assignment U (I.image q) (hsupply L hL₃)
      (le_trans Finset.card_image_le hIle) hUle
  have hqr : ∀ i ∈ I, ∀ k ∈ U, q i ≠ r k := by
    intro i hi k hk hcon
    exact (hrmem k hk).2 (Finset.mem_image.mpr ⟨i, hi, hcon⟩)
  -- the selected primes are smaller than `L!`
  have hfacbig : 2 * L ^ 3 ≤ L.factorial := two_mul_cube_le_factorial (by omega)
  have hLsqR : ((L : ℝ)) ^ (2 - α₀) ≤ (L : ℝ) ^ 2 :=
    calc ((L : ℝ)) ^ (2 - α₀) ≤ (L : ℝ) ^ (((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hLone (by push_cast; linarith)
      _ = (L : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
  have hqfac : ∀ i ∈ I, q i < L.factorial := by
    intro i hi
    have h1 : (q i : ℝ) < 2 * (L : ℝ) ^ (2 - α₀) := (hIprop i hi).2.2.2.2.2
    have h4 : (q i : ℝ) < 2 * (L : ℝ) ^ 2 := by linarith
    have h5 : q i < 2 * L ^ 2 := by exact_mod_cast h4
    have h6 : 2 * L ^ 2 ≤ 2 * L ^ 3 := by nlinarith
    omega
  have hlogle : Real.log L ≤ (L : ℝ) := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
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
  -- Step 4
  obtain ⟨C, hCw⟩ :=
    exists_cover_from_data I q U r
      (fun i hi => ⟨(hIprop i hi).1, (hIprop i hi).2.1, (hIprop i hi).2.2.1,
        (hIprop i hi).2.2.2.1, (hIprop i hi).2.2.2.2.1, hqfac i hi⟩)
      hqinj hUdef hrfac hrinj hqr
  refine ⟨C, ?_⟩
  -- Step 5: the weight bookkeeping
  have hlog2 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog21 : (0 : ℝ) ≤ Real.log 21 := Real.log_nonneg (by norm_num)
  have hloglog : (0 : ℝ) ≤ Real.log (Real.log L) := Real.log_nonneg hlogone
  have hsum1 : ∑ i ∈ I, Real.log (q i)
      ≤ (I.card : ℝ) * Real.log 2 + (I.card : ℝ) * ((2 - α₀) * Real.log L) := by
    have hpt : ∀ i ∈ I, Real.log (q i) ≤ Real.log 2 + (2 - α₀) * Real.log L := by
      intro i hi
      have h1 : (q i : ℝ) < 2 * (L : ℝ) ^ (2 - α₀) := (hIprop i hi).2.2.2.2.2
      have hqpos : (0 : ℝ) < (q i : ℝ) := by
        have := (hIprop i hi).2.2.1.pos
        exact_mod_cast this
      have h2 : Real.log (q i) ≤ Real.log (2 * (L : ℝ) ^ (2 - α₀)) :=
        Real.log_le_log hqpos (le_of_lt h1)
      have h3 : Real.log (2 * (L : ℝ) ^ (2 - α₀)) = Real.log 2 + (2 - α₀) * Real.log L := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hLpos _)),
          Real.log_rpow hLpos]
      linarith [h2, h3.le, h3.ge]
    have := Finset.sum_le_card_nsmul I (fun i => Real.log (q i))
      (Real.log 2 + (2 - α₀) * Real.log L) hpt
    simpa [nsmul_eq_mul] using this
  have hsum2 : ∑ k ∈ U, Real.log (r k)
      ≤ (U.card : ℝ) * Real.log 21 + (U.card : ℝ) * Real.log L
        + (U.card : ℝ) * Real.log (Real.log L) := by
    have hpt : ∀ k ∈ U, Real.log (r k) ≤ Real.log 21 + Real.log L + Real.log (Real.log L) := by
      intro k hk
      have h1 : (r k : ℝ) ≤ 21 * (L : ℝ) * Real.log L := hrbound k hk
      have hrpos : (0 : ℝ) < (r k : ℝ) := by
        have := (hrfac k hk).1.pos
        exact_mod_cast this
      have h2 : Real.log (r k) ≤ Real.log (21 * (L : ℝ) * Real.log L) := Real.log_le_log hrpos h1
      have h3 : Real.log (21 * (L : ℝ) * Real.log L)
          = Real.log 21 + Real.log L + Real.log (Real.log L) := by
        rw [Real.log_mul (by positivity) (ne_of_gt hlogpos),
          Real.log_mul (by norm_num) (ne_of_gt hLpos)]
      linarith [h2, h3.le, h3.ge]
    have := Finset.sum_le_card_nsmul U (fun k => Real.log (r k))
      (Real.log 21 + Real.log L + Real.log (Real.log L)) hpt
    simpa [nsmul_eq_mul] using this
  -- cardinality relations, in ℝ
  have hcards : (U.card : ℝ) + 2 * (I.card : ℝ) = (L : ℝ) - 1 := by
    have : ((U.card + 2 * I.card + 1 : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hcompl'
    push_cast at this
    linarith
  have hIbig : 9 * (L : ℝ) / 400 ≤ (I.card : ℝ) := by linarith
  have hIleR : (I.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hIle
  have hUleR : (U.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hUle
  -- the analytic threshold
  have hthr : Real.log 2 + Real.log 21 + Real.log (Real.log L) ≤ α₀ / 80 * Real.log L :=
    log_threshold_bound hα0 (by linarith) hlogL
  -- assemble
  have e4 : (I.card : ℝ) * Real.log 2 ≤ (L : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hIleR hlog2
  have e5 : (9 * (L : ℝ) / 400) * (α₀ * Real.log L)
      ≤ (I.card : ℝ) * (α₀ * Real.log L) :=
    mul_le_mul_of_nonneg_right hIbig (by positivity)
  have e2 : (U.card : ℝ) * (Real.log 21 + Real.log (Real.log L))
      ≤ (L : ℝ) * (Real.log 21 + Real.log (Real.log L)) :=
    mul_le_mul_of_nonneg_right hUleR (by linarith)
  have hC : ((U.card : ℝ) + 2 * (I.card : ℝ)) * Real.log L = ((L : ℝ) - 1) * Real.log L := by
    rw [hcards]
  have hD : (L : ℝ) * (Real.log 2 + Real.log 21 + Real.log (Real.log L))
      ≤ (L : ℝ) * (α₀ / 80 * Real.log L) :=
    mul_le_mul_of_nonneg_left hthr (le_of_lt hLpos)
  rw [hCw]
  nlinarith [hsum1, hsum2, e4, e5, e2, hC, hD, hlogpos, hLpos]
end FactorialHypergraph
