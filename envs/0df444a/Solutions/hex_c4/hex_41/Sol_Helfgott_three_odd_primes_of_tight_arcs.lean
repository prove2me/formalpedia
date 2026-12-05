-- Prove2me | solution 1 for Helfgott.three_odd_primes_of_tight_arcs
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-05T05:15:41.590162+00:00
-- url     : https://prove2.me/submissions/795bb901-4ea8-46da-a919-4d5bfe0d7740

import Theorems.hex_99.hex_26.Thm_Helfgott_weighted_count_gap_of_tight_arcs
import Theorems.hex_65.hex_1d.Thm_Helfgott_bad_weighted_triples_le
import Theorems.hex_2c.hex_1a.Thm_Helfgott_etaPlus_abs_le
import Theorems.hex_a2.hex_94.Thm_Helfgott_etaStar_abs_le
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib.Tactic

open MeasureTheory
open scoped BigOperators

/-
`Helfgott.three_odd_primes_of_tight_arcs`, reduced to four platform theorems:

* `Helfgott.weighted_count_gap_of_tight_arcs` -- arc bounds give a positive weighted count
* `Helfgott.bad_weighted_triples_le`           -- triples with a non-(odd prime) entry are few
* `Helfgott.etaPlus_abs_le`, `Helfgott.etaStar_abs_le` -- the uniform weight bounds

Only the extraction step (bad triples cannot exhaust the positive count) is carried out here.
-/

theorem solution (N : ℕ) (hN : 10 ^ 27 ≤ N) (hodd : Odd N)
    (hmajor : (1058259/1000000 : ℝ)*((Helfgott.goldbachScale N)^2/49) ≤
      (∫ α in Helfgott.majorArcs 8 150000 (Helfgott.goldbachScale N),
        Helfgott.ternaryIntegrand (Helfgott.goldbachScale N) N α
          ∂AddCircle.haarAddCircle).re)
    (hminor : Helfgott.minorArcMass (Helfgott.goldbachScale N) ≤
      (100948/100000 : ℝ)*((Helfgott.goldbachScale N)^2/49)) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ N = p + q + r := by
  classical
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (by norm_num : (0 : ℕ) < 10 ^ 27) hN
  have hcount := Helfgott.weighted_count_gap_of_tight_arcs N hNpos hmajor hminor
  have hbad := Helfgott.bad_weighted_triples_le
    (fun n => Helfgott.etaPlus ((n : ℝ) / Helfgott.goldbachScale N))
    (fun n => Helfgott.etaStar ((n : ℝ) / Helfgott.goldbachScale N))
    (fun n => Helfgott.etaPlus_abs_le _)
    (fun n => Helfgott.etaStar_abs_le _) N hN
  have hgap := hbad.trans_lt hcount
  by_contra hnone
  have hsets : Helfgott.badTripleIndices N = Helfgott.tripleIndices N := by
    apply Finset.ext
    intro t
    simp only [Helfgott.badTripleIndices, Finset.mem_filter]
    constructor
    · exact fun ht => ht.1
    · intro ht
      refine ⟨ht, ?_⟩
      intro hgood
      have hsum := (Finset.mem_filter.mp ht).2
      exact hnone ⟨t.1.1, t.1.2, t.2, hgood.1.1, hgood.2.1.1, hgood.2.2.1,
        hgood.1.2, hgood.2.1.2, hgood.2.2.2, hsum.symm⟩
  rw [hsets] at hgap
  exact (lt_irrefl _ hgap)
