-- Prove2me | solution 1 for Gaps246.prime_pair_distribution_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:49:42.509684+00:00
-- url     : https://prove2.me/submissions/ba62fc90-93d4-468c-96c2-0f8c90f6586f

import Theorems.hex_25.hex_20.Thm_Gaps246_prime_error_by_modulus
import Theorems.hex_7d.hex_58.Thm_Gaps246_prime_pair_crt_envelope
import Theorems.hex_f9.hex_bc.Thm_Gaps246_weighted_prime_window
import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
open scoped ArithmeticFunction.zeta
set_option maxHeartbeats 1500000 in
theorem solution
    (h : Fin 50 → ℕ) (hm : StrictMono h)
    (ha : Finset.Admissible (Finset.image h Finset.univ))
    (ε θ : ℝ) (he : 0 ≤ ε) (he1 : ε ≤ 1) (ht : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hh : θ < 1 / 2) (hr : 1 + ε < 1 / θ)
    (δ : ℝ) (hd : δ ∈ Set.Ioo (0 : ℝ) (θ / 2))
    (hLD : Nat.HasLevelOfDistribution Set.univ θ 1) :
    ∃ C T : ℝ, 0 ≤ C ∧ ∀ N : ℕ, T ≤ (N:ℝ) →
      (∀ m : Fin 50, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
        (pairMod N d e : ℝ) ≤ (N:ℝ)^θ) →
      ∀ v : ZMod (W N), (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        primeError h N v δ θ ε ≤ C * N / (Real.log N)^252 := by

  classical
  obtain ⟨C,T,hC,hpair⟩ := Gaps246.prime_pair_crt_envelope h hm δ θ ε
  obtain ⟨B,U,hB,hsum⟩ := Gaps246.weighted_prime_window 50 θ ht hLD
  refine ⟨50 * (C * B), max T U, by positivity, ?_⟩
  intro N hN hmod v hv
  obtain ⟨htn,hun⟩ := max_le_iff.mp hN
  let E := (fun (N q : ℕ) => (1:ℝ) + ⨆ a : (ZMod q)ˣ,
        |((#{n ∈ Ioc N (2*N) | n.Prime ∧ ((n : ℕ) : ZMod q) = a.val}) : ℝ) -
          ((#{n ∈ Ioc N (2*N) | n.Prime}) : ℝ) / q.totient|) N
  have hn : ∀ q, 0 ≤ C * E q := by
    intro q
    refine mul_nonneg hC (add_nonneg zero_le_one ?_)
    exact Real.iSup_nonneg fun _ => abs_nonneg _
  refine (Gaps246.prime_error_by_modulus (by decide : 0 < 50) h v δ θ ε
    (fun q => C * E q) hn hmod (hpair N htn v hv)).trans ?_
  let divWt := fun q : ℕ => (((ζ ^ (3*50) : ArithmeticFunction ℕ) q):ℝ)
  let Q := Icc 1 ⌊(N:ℝ)^θ⌋₊
  have he : (∑ q ∈ Q, divWt q * (C * E q)) = C * ∑ q ∈ Q, divWt q * E q := by
    rw [mul_sum]
    exact sum_congr rfl fun q _ => mul_left_comm _ _ _
  change (↑(50:ℕ):ℝ) * (∑ q ∈ Q, divWt q * (C * E q)) ≤ _
  rw [he]
  have hx : (∑ q ∈ Q, divWt q * E q) ≤ B * N / (Real.log N)^252 := hsum N hun
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx hC)
    (by norm_num : (0:ℝ) ≤ 50)).trans_eq ?_
  ring
