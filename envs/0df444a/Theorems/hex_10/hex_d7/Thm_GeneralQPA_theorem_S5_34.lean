-- Prove2me | Theorems.hex_10.hex_d7.Thm_GeneralQPA_theorem_S5_34
-- name    : GeneralQPA.theorem_S5_34
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:26.477531+00:00
-- url     : https://prove2.me/theorems/10d7b1d4-91de-582a-be8f-a0b2e2c24d5a
-- title:
--   Theorem S5.34 — nonasymptotic sector-wise one-site bounds
-- statement:
--   Let $p$ be a sorted spectrum with $p_k$ nondegenerate, $[\varsigma]\vdash_d n$, $m\ge1$, $[\mu]$ the overhang removal environment and $i^*$ its terminal row. Then
--
--   $$ {}^kf^{[\varsigma][m]}_{[\mu],\mathrm{one}}\ge1-\frac1{\tilde\Delta_{k-1,k}}\sum_{i=1}^{k-1}\frac{p_i}{D_{i,k}}-\frac1{\Delta_{k,k+1}}\sum_{i=k+1}^d\frac{p_i}{D_{k,i}}-(i^*-k)\frac{m-\Delta_{k,k+1}}{m(\Delta_{k,k+1}+(i^*-k))},$$
--
--   and for every valid environment $[\lambda]$,
--
--   $$ {}^kf^{[\varsigma][m]}_{[\lambda],\mathrm{one}}\le1-\frac{i^*-k}{\tilde\Delta_{k,i^*}}\,\frac{m-\Delta_{k,i^*}}{m}\Big(1-\frac1{\Delta_{k,k+1}}\Big(1+\sum_{i=k+1}^d\frac{p_i}{D_{k,i}}\Big)\Big),$$
--
--   with $\tilde\Delta_{i,j}=\Delta_{i,j}+(j-i)$.
--
--   Differences from the source:
--   - reading: the nonasymptotic setting → p sorted (Definition 1) with p_k nondegenerate, other eigenvalues arbitrary; reason: Definition 1 and Section S5
--   - encoding: 1/∆_{k,k+1} with ∆_{k,k+1} = 0 (bounds ±∞) → hypothesis ∆_{k,k+1} > 0 for k < d; reason: excludes only the case where the printed bounds are undefined
--   - encoding: terms with ∆_{k,k+1} at k = d (there i* = k) → if-then-else terms equal to 0 at k = d; reason: empty sums and (i* − k) = 0
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.34, p. 64 (PDF 80)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.34, PDF 80. For `[ς] ⊢_d n`, `m ≥ 1`, `[µ]` the overhang removal rule with terminal
index `i*`:
`kf^{[ς] [m]}_{[µ], one} ≥ 1 − (1/∆̃_{k−1,k}) Σ_{i<k} p_i/D_{i,k} − (1/∆_{k,k+1}) Σ_{i>k} p_i/D_{k,i}
  − (i* − k)(m − ∆_{k,k+1})/(m(∆_{k,k+1} + (i* − k)))` (Eq. (S477)), and for every valid environment
`[λ]`: `kf^{[ς] [m]}_{[λ], one} ≤ 1 − ((i* − k)/∆̃_{k,i*})((m − ∆_{k,i*})/m)(1 − (1/∆_{k,k+1})(1 + Σ_{i>k} p_i/D_{k,i}))`
(Eq. (S478)). Terms with `∆_{k,k+1}` are absent at `k = d` (there `i* = k`); `∆_{k,k+1} > 0` is
assumed for `k < d`. -/
theorem theorem_S5_34 {d n : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (ς : YD d) (hς : IsPartitionOf n ς) (m : ℕ) (hm : 1 ≤ m)
    (hgap : ∀ h : k.val + 1 < d, 0 < ς k - ς (nextRow k h)) :
    let μ := overhangRemoval ς k m
    let istar := terminalRow ς k m
    let r : ℝ := (istar.val : ℝ) - k.val
    let Sa : ℝ := ∑ i ∈ Finset.univ.filter (· < k), p i / specGap p i k
    let Sb : ℝ := ∑ i ∈ Finset.univ.filter (k < ·), p i / specGap p k i
    let g : ℝ := if h : k.val + 1 < d then ((ς k - ς (nextRow k h) : ℤ) : ℝ) else 0
    (1 - (if h : 0 < k.val then 1 / (shiftedGap ς ⟨k.val - 1, by omega⟩ k : ℝ) * Sa else 0) -
        (if k.val + 1 < d then 1 / g * Sb else 0) -
        (if k.val + 1 < d then r * ((m : ℝ) - g) / ((m : ℝ) * (g + r)) else 0) ≤
      sectorUtilityOne ς μ m k p) ∧
    (∀ lam : YD d, IsValidEnv ς lam m →
      sectorUtilityOne ς lam m k p ≤
        1 - (if k.val + 1 < d then
              r / (shiftedGap ς k istar : ℝ) * (((m : ℝ) - (gap ς k istar : ℝ)) / m) *
                (1 - 1 / g * (1 + Sb)) else 0)) := by sorry

end GeneralQPA
