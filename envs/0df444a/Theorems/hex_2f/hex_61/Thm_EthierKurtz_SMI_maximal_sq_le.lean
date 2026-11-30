-- Prove2me | Theorems.hex_2f.hex_61.Thm_EthierKurtz_SMI_maximal_sq_le
-- name    : EthierKurtz.SMI.maximal_sq_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:36:03.730494+00:00
-- url     : https://prove2.me/theorems/2f61efb3-3c18-579e-b673-d631e0d8f81f
-- title:
--   A maximal inequality for partial sums of adapted sequences
-- statement:
--   Let $(X_k)_{k\ge0}$ be square-integrable random variables adapted to a filtration $(\mathcal F_k)_{k\ge0}$, and $S_j=\sum_{k<j}X_k$. For every $n$,
--
--   $$
--   E\Big[\max_{0\le j\le n}S_j^2\Big]\le 8\sum_{k<n}E[X_k^2]+24\sum_{k<n}E\Big|X_k\,E\Big[\sum_{j=k+1}^{n-1}X_j\,\Big|\,\mathcal F_k\Big]\Big| .
--   $$
--
--   This is a version of Corollary 6 of Merlevède–Peligrad–Utev, obtained from Garsia's telescoping argument. It extends Doob's inequality to non-martingale sequences, the correction term measuring how far the sequence is from having martingale differences; it is the tool for maximal estimates of partial sums of mixing sequences.
-- source:
--   Dedecker & Rio, On the functional central limit theorem for stationary processes, Ann. IHP 36 (2000), relation (3.4); Merlevède, Peligrad & Utev, Probab. Surveys 3 (2006), Propositions 3–4 and Corollary 6, pp. 5–6

import Mathlib
import Definitions.hex_03.hex_f0.Def_EthierKurtz_stationaryLpMixing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem maximal_sq_le {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (hadapt : ∀ k, Measurable[ℱ k] (X k))
    (hL2 : ∀ k, MemLp (X k) 2 P) (n : ℕ) :
    ∫ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, X k ω) ^ 2) ∂P ≤
      8 * ∑ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P +
      24 * ∑ k ∈ Finset.range n,
        ∫ ω, |X k ω * (P[fun ω' => ∑ j ∈ Finset.Ico (k + 1) n, X j ω' | ℱ k]) ω| ∂P := by sorry

end EthierKurtz.SMI
