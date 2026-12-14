-- Prove2me | Theorems.hex_3f.hex_b5.Thm_GeneralQPA_lemma_S4_30
-- name    : GeneralQPA.lemma_S4_30
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:09.79161+00:00
-- url     : https://prove2.me/theorems/3fb57e62-afa7-56aa-925f-096111cf0f09
-- title:
--   Lemma S4.30 — Lipschitz continuity of the one-site first-order coefficient
-- statement:
--   For a nondegenerate sorted spectrum $p$ and $0<\epsilon<\min_{i<j}D_{i,j}$, the first-order coefficient of Eq. (S257),
--
--   $$c'([\bar\varsigma])=\sum_{i\ne k}\frac{p_i}{\bar\Delta_{k,i}D_{k,i}}+\sum_{i=k+1}^{i^*}\Big(\frac1{\bar\Delta_{k,i}}-\frac1R\Big),$$
--
--   is Lipschitz on $R_\epsilon$ (Euclidean norm), with a constant independent of $R>0$.
--
--   Differences from the source:
--   - reading: 'Lipschitz in [ς̄] ∈ R_ϵ, uniformly over R > 0' → ∃ L ∀ R > 0 ∀ x, y ∈ R_ϵ: |c′(x) − c′(y)| ≤ L ‖x − y‖₂; reason: Eq. (S265)
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.30, p. 40 (PDF 56)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.30 (Uniform Lipschitz continuity of the one-site coefficient), PDF 56. The first-order
coefficient of Eq. (S257) is Lipschitz on `R_ϵ`, uniformly over `R > 0`. -/
theorem lemma_S4_30 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 < R → ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ,
      |oneSiteCoeff p k R x - oneSiteCoeff p k R y| ≤ L * l2dist x y := by sorry

end GeneralQPA
