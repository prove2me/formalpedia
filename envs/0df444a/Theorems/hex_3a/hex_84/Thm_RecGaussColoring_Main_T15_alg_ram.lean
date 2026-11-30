-- Prove2me | Theorems.hex_3a.hex_84.Thm_RecGaussColoring_Main_T15_alg_ram
-- name    : RecGaussColoring.Main.T15.alg_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:36.687517+00:00
-- url     : https://prove2.me/theorems/3a845d35-383e-4f86-b0de-db952997c792
-- title:
--   The explicit algorithm runs on the integer RAM in polynomial time
-- statement:
--   For every rational $c$ there are an integer-RAM program $P$ (the CongruencyTU cost model) and polynomials $p, q$ with the following properties. For every graph $G$ on $n$ vertices, $p(n)$ is at least the coin budget of `alg c`. For every coin string $s \in \{0,1\}^{p(n)}$, the run of $P$ on `encGraph G` with coins $s$
--   1. halts within cost $p(n)$,
--   2. keeps every register at bit length at most $q(\sigma(\mathtt{encGraph}\,G) + n)$,
--   3. outputs exactly `alg c (encGraph G) s`.
--
--   This is the implementation half of Theorem 1.5: the explicit algorithm is a strongly polynomial randomized algorithm.
--
--   **Formalization Note.** All arithmetic of `alg` is exact rational arithmetic on numbers of polynomially many bits (ellipsoid with fixed-point rounding, Taylor sums, integer square roots, sampler bisection). Suggested routes: the Complexitylib $\to$ CongruencyTU bridge, or the KCF RAM structured-code compiler.
-- source:
--   Narang–Tang, Improved SDP Coloring of 3-Colorable Graphs (STOC 2027 submission #295), Theorem 1.5 (p. 5) and its proof in §3.2 (p. 21); Gaussian sampler: STOC2027BoolCSP Lemma 7.3. Cost model: CongruencyTU integer RAM (Nägele–Santiago–Zenklusen, arXiv:2109.03148).

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding

open scoped RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology
noncomputable section

namespace RecGaussColoring.Main.T15

/-- The explicit algorithm `alg c` is implemented by one integer-RAM program (the CongruencyTU
cost model) with polynomial cost, polynomial register bit length and polynomially many coins in
the number of vertices; the coin budget of `alg c` fits in the coins provided. -/
theorem alg_ram (c : ℚ) :
  ∃ (P : CongruencyTU.Program) (p q : Polynomial ℕ), ∀ I : Graph3,
    coinBudget I.n ≤ p.eval I.n ∧ ∀ s : Fin (p.eval I.n) → Bool,
      CongruencyTU.RunBounded P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
        (p.eval I.n) q I.n ∧
      CongruencyTU.outputAfter P CongruencyTU.noOracle (CongruencyTU.extendCoins s) (encGraph I)
        (p.eval I.n) = alg c (encGraph I) (CongruencyTU.extendCoins s) := by sorry

end RecGaussColoring.Main.T15
