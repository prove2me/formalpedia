-- Prove2me | Theorems.hex_12.hex_4a.Thm_GeneralQPA_lemma_S4_18
-- name    : GeneralQPA.lemma_S4_18
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:22.533166+00:00
-- url     : https://prove2.me/theorems/124ad6dd-86f2-5804-b538-38fb67313fcf
-- title:
--   Lemma S4.18 — Lipschitz bound on $C_R$ uniform in $R$
-- statement:
--   For a nondegenerate sorted spectrum $p$ and $0<\epsilon<\min_{i<j}D_{i,j}$ there is $L_{d,p,\epsilon}<\infty$ such that for every $R\ge0$ and all $[\bar\varsigma],[\bar\varsigma']\in R_\epsilon$,
--
--   $$\big|C_R([\bar\varsigma])-C_R([\bar\varsigma'])\big|\le L_{d,p,\epsilon}\,\big\|[\bar\varsigma]-[\bar\varsigma']\big\|_2,$$
--
--   where $C_R$ is the main term of Eq. (S177). This is the Lipschitz hypothesis needed to average the extensive expansion with Lemma S2.3.
--
--   Differences from the source:
--   - reading: the asymptotic standing assumptions → p sorted and strictly decreasing, 0 < ϵ < min_{i<j} D_{i,j}; reason: Eq. (35) and Section S6 A
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S4.18, p. 31 (PDF 47)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S4.18 (Uniform Lipschitz bound for the overhang main term), PDF 47. There is
`L_{d,p,ϵ} < ∞` with `|C_R([ς̄]) − C_R([ς̄′])| ≤ L ‖[ς̄] − [ς̄′]‖₂` for every `R ≥ 0` and
`[ς̄], [ς̄′] ∈ R_ϵ` (Eq. (S180)). -/
theorem lemma_S4_18 {d : ℕ} (p : Fin d → ℝ) (hp : IsNondegSpectrum p) (k : Fin d) (ϵ : ℝ)
    (hϵ : IsAdmissibleEps p ϵ) :
    ∃ L : ℝ, ∀ R : ℝ, 0 ≤ R → ∀ x ∈ typicalRegion p ϵ, ∀ y ∈ typicalRegion p ϵ,
      |mainTermAll p k R x - mainTermAll p k R y| ≤ L * l2dist x y := by sorry

end GeneralQPA
