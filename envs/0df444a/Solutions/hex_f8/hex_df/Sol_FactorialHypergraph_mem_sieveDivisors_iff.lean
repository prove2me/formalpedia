-- Prove2me | solution 1 for FactorialHypergraph.mem_sieveDivisors_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:10.089727+00:00
-- url     : https://prove2.me/submissions/8bcd527d-ecd4-4524-bab2-3135d408492e

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
import Theorems.hex_60.hex_ce.Thm_FactorialHypergraph_squarefree_prod_primes

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} (hP : ∀ ℓ ∈ P, Nat.Prime ℓ) (d : ℕ) :
    d ∈ sieveDivisors P ↔ d ∣ ∏ ℓ ∈ P, ℓ := by
  classical
  constructor
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht)
  · intro hd
    have hprodpos : 0 < ∏ ℓ ∈ P, ℓ := Finset.prod_pos (fun ℓ hl => (hP ℓ hl).pos)
    have hsq : Squarefree d := (squarefree_prod_primes hP).squarefree_of_dvd hd
    have hsub : d.primeFactors ⊆ P := by
      have h1 : d.primeFactors ⊆ (∏ ℓ ∈ P, ℓ).primeFactors :=
        Nat.primeFactors_mono hd hprodpos.ne'
      rw [Nat.primeFactors_prod hP] at h1
      exact h1
    refine Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hsub, ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsq
end FactorialHypergraph
