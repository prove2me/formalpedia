-- Prove2me | Theorems.hex_1f.hex_24.Thm_GeneralQPA_lemma_S4_17
-- name    : GeneralQPA.lemma_S4_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:31.253479+00:00
-- url     : https://prove2.me/theorems/1f2482b3-cb37-56d4-9890-386e60cca638
-- title:
--   Lemma S4.17 — continuity of the extensive main term $C_R([\bar\varsigma])$
-- statement:
--   For a nondegenerate sorted spectrum $p$, $0<\epsilon<\min_{i<j}D_{i,j}$ and fixed $R\ge0$, the main term of Eq. (S177),
--
--   $$C_R([\bar\varsigma])=\prod_{i=k+1}^{i^*}\frac{\bar\Delta_{k,i}D_{k,i}}{p_kR}\prod_{i\notin\{k,\dots,i^*\}}\frac{D_{k,i}}{D_{k,i}+p_iR/\bar\Delta_{k,i}},\qquad i^*=\min\{i\mid\bar\Delta_{k,i+1}>R\}\ (\bar\Delta_{k,d+1}=\infty),$$
--
--   is continuous on $R_\epsilon$: the branch formulas agree where the terminal index changes.
--
--   Differences from the source:
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.17, p. 30 (PDF 46)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.17 (Continuity of the overhang main term), PDF 46. For fixed `R ≥ 0`, the main term
`C([ς̄])` of Eq. (S177) is continuous on `R_ϵ`. -/
theorem lemma_S4_17 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (mainTermAll p k R) (typicalRegion p ϵ) := by sorry

end GeneralQPA
