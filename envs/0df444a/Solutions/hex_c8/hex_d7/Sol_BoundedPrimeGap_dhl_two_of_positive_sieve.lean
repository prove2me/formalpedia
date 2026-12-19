-- Prove2me | solution 1 for BoundedPrimeGap.dhl_two_of_positive_sieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:43:53.336991+00:00
-- url     : https://prove2.me/submissions/df3f8a52-fc1c-4913-8382-60872ea06ce2

import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
open PrimeGaps Finset BoundedPrimeGap
open scoped PrimeGaps.sieveModulus

private theorem to_finset_admissible {k : ℕ} (h : Fin k → ℕ)
    (ha : IsAdmissible h) : Finset.Admissible (Finset.image h Finset.univ) := by
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hn := ha.2 p hp
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨a, ha'⟩ := hn
  refine ⟨a.val, ?_⟩
  intro x hx heq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  apply ha' i
  rw [← ZMod.natCast_zmod_val a]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr heq

theorem solution {k : ℕ}
    (hpos : ∀ h : Fin k → ℕ, StrictMono h → Finset.Admissible (Finset.image h Finset.univ) →
      ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∀ v : ZMod (W N),
        (∀ i, ((v.val : ℤ) + h i).gcd (W N) = 1) →
        ∃ l : (Fin k → ℕ) → ℝ, S₁ h l N v < S₂ h l N v) :
    BoundedPrimeGap.DHL k 2 := by
  intro h ha
  have hadm := to_finset_admissible h ha
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨N, hN, hp⟩ := hpos h ha.1 hadm M
  obtain ⟨v, hv⟩ := hadm.exists_zmod_gcd_eq_one N
  obtain ⟨l, hl⟩ := hp v hv
  apply (not_le_of_gt hl)
  unfold S₂ S₁
  refine Finset.sum_le_sum fun n hn => ?_
  have hmn := lt_of_le_of_lt hN (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
  have hc : (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card ≤ 1 := by
    by_contra! hbad
    exact (not_le_of_gt hmn) (hM (a := n) (show 2 ≤ _ from hbad))
  exact mul_le_of_le_one_left w_nonneg (by exact_mod_cast hc)
