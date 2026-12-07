-- Prove2me | Theorems.hex_0a.hex_2d.Thm_GeneralQPA_theorem_S2_8
-- name    : GeneralQPA.theorem_S2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:24.255842+00:00
-- url     : https://prove2.me/theorems/0a2d5dac-4aa2-5e9b-930f-6fa37d181b50
-- title:
--   Theorem S2.8 — closed form of the all-site utility component
-- statement:
--   Let $[\varsigma]\vdash_d n$, let $\mathbf m=(m_1,\dots,m_d)$ be a removal vector with $0\le m_i\le\varsigma_i-\varsigma_{i+1}$ ($\varsigma_{d+1}=-\infty$), $m=\sum_i m_i$, and $[\mu]=[\varsigma-\mathbf m]$. For a Gelfand–Tsetlin pattern $\{w\}\vdash[\varsigma]$ write $\tilde w_{i,b}=w_{i,b}-i$ (so $w_{i,d}=\varsigma_i$). The utility component $f^{[\mu][m]}_{[\varsigma],\mathrm{all}}(\{w\})=\sum_{\{v\}\vdash[\mu]}|\mathrm{CGC}(\{v\},\{d\cdots d\}\,|\,\{w\})|^2$ equals
--
--   $$f^{[\mu][m]}_{[\varsigma],\mathrm{all}}(\{w\})=\binom{m}{\mathbf m}\frac{\prod_{1\le i\le d,\ 1\le j\le d-1}(\tilde w_{j,d-1}-\tilde w_{i,d})^{\overline{m_i}}}{\prod_{1\le i,j\le d,\ i\ne j}(\tilde w_{j,d}-\tilde w_{i,d}+1)^{\overline{m_i}}},$$
--
--   with rising factorials $x^{\overline{r}}=x(x+1)\cdots(x+r-1)$ and the multinomial coefficient $\binom{m}{\mathbf m}$.
--
--   This closed form is the starting point of every sector-wise asymptotic and nonasymptotic estimate.
--
--   **Formalization Note** The utility component is $\|(I_{[\mu]}\otimes\langle d\cdots d|)\,W\,|\{w\}\rangle\|^2$ for a unit Gelfand–Tsetlin vector $|\{w\}\rangle$ (the vector lying, for every level $j$, in the $U(j)$-isotypic component of type $w_{\cdot,j}$, defined by Haar-integral projectors) and any $SU(d)$-intertwiner $W$; both are unique up to phases, which cancel.
--
--   Differences from the source:
--   - encoding: |CGC({v},{d⋯d}|{w})|² in the Condon–Shortley GT basis → ‖(I ⊗ ⟨d⋯d|) W v‖² for any unit vector v in the GT line of {w} (U(j)-isotypic projectors) and any SU(d)-equivariant isometry W; reason: phases of the GT vector and of W cancel in the squared modulus summed over an orthonormal basis of W_[µ]
--   - encoding: target symbol d after the reindexing (S56) → target symbol Fin d index d − 1; GT entries w_{i,b} as Lean w (i−1) (b−1); reason: a relabelling
--   - encoding: d ≥ 1 implicit → hypothesis 1 ≤ d; reason: the target symbol d must exist
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S2.8, p. 12 (PDF 28)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S2.8, PDF 28. For `[ς] ⊢_d n`, a removal vector `m = (m_1, …, m_d)` with
`0 ≤ m_i ≤ ∆_{i,i+1}` (`∆_{d,d+1} = ∞`), `[µ] = [ς − m]`, `m = Σ m_i`, and every GT pattern
`{w} ⊢ [ς]`, the utility component (target symbol `d`) is
`binom(m; m) Π_{i, j ≤ d−1} (w̃_{j,d−1} − w̃_{i,d})^{\overline{m_i}} / Π_{i ≠ j} (w̃_{j,d} − w̃_{i,d} + 1)^{\overline{m_i}}`,
`w̃_{i,b} = w_{i,b} − i` (Eq. (S60)). -/
theorem theorem_S2_8 {d n : ℕ} (hd : 1 ≤ d) (ς : YD d) (hς : IsPartitionOf n ς)
    (mv : Fin d → ℕ) (hmv : ∀ (i : Fin d) (h : i.val + 1 < d), (mv i : ℤ) ≤ ς i - ς (nextRow i h))
    (w : Fin d → Fin d → ℤ) (hw : w ∈ gtPatterns ς) :
    utilityComponent ς (fun i => ς i - mv i) (∑ i, mv i) ⟨d - 1, by omega⟩ w =
      (Nat.multinomial Finset.univ mv : ℝ) *
        (∏ i : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin d => j.val + 1 < d),
            rising (((gtEntry w j.val (d - 2) - (j : ℤ)) - (ς i - (i : ℤ)) : ℤ) : ℝ) (mv i)) /
        (∏ i : Fin d, ∏ j ∈ Finset.univ.erase i,
            rising ((((ς j - (j : ℤ)) - (ς i - (i : ℤ)) + 1 : ℤ)) : ℝ) (mv i)) := by sorry

end GeneralQPA
