-- Prove2me | solution 1 for P2M_FactorialHypergraph_primeCountingUpper_of_wienerIkehara__8159872a4e97
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:17:55.665898+00:00
-- url     : https://prove2.me/submissions/acb483d6-030b-4751-a329-a42b272471d5

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Theorems.hex_9a.hex_a0.Thm_FactorialHypergraph_primeCountingUpper_of_wienerIkehara

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution
    (hWI : ∀ (f : ℕ → ℝ) (A : ℝ) (F : ℂ → ℂ), (∀ n, 0 ≤ f n) →
      (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) →
      Set.EqOn F (fun s => LSeries (fun n => (f n : ℂ)) s - (A : ℂ) / (s - 1)) {s | 1 < s.re} →
      ContinuousOn F {s | 1 ≤ s.re} →
      Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.range ⌊x⌋₊, f n) / x) atTop (nhds A)) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y :=
  primeCountingUpper_of_wienerIkehara hWI
end FactorialHypergraph
