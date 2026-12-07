-- Prove2me | Theorems.hex_0e.hex_e4.Thm_GeneralQPA_lemma_S2_7
-- name    : GeneralQPA.lemma_S2_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:22.305508+00:00
-- url     : https://prove2.me/theorems/0ee4a03f-bbcc-5733-9e0d-a61bacaf4dab
-- title:
--   Lemma S2.7 — concentration of SW row lengths at $np_k$
-- statement:
--   Let $p$ be a sorted spectrum and $[\varsigma]\sim\mathrm{SW}(p,n)$. For $\alpha\ge0$ and $1\le k\le d$,
--
--   $$\Pr\big(|\varsigma_k-np_k|\ge n\alpha\big)\le 2e^{-(\sqrt n\,\alpha-2)^2/8}.$$
--
--   The row-length concentration bounds the failure probability of the postselection step in the implementations.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit → every n; reason: no instance changes for n ≥ 1
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.7, p. 11 (PDF 27)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.7 (Upper bound on probability of row-length deviations), PDF 27. For a sorted
spectrum `p`, `α ≥ 0` and `1 ≤ k ≤ d`: `Pr(|ς_k − n p_k| ≥ nα) ≤ 2e^{−(√n α − 2)²/8}` (Eq. (S53)). -/
theorem lemma_S2_7 {d : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (n : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (k : Fin d) :
    swPr p n (fun ς => (n : ℝ) * α ≤ |(ς k : ℝ) - n * p k|) ≤
      2 * Real.exp (-(Real.sqrt n * α - 2) ^ 2 / 8) := by sorry

end GeneralQPA
