-- Prove2me | Theorems.hex_3c.hex_57.Thm_HypercubeBirkhoffGapV3_hopf_row_tv_contraction
-- name    : HypercubeBirkhoffGapV3.hopf_row_tv_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:28:53.69904+00:00
-- url     : https://prove2.me/theorems/3c57425b-167a-559c-b3a5-1005baa5d28f
-- title:
--   Hopf row tv contraction: Theorem 1b (Matrix-Level Row-Pair Total-Variation Contraction — Non-Strict AND Strict):
-- statement:
--   Theorem 1b (Matrix-Level Row-Pair Total-Variation Contraction — Non-Strict AND Strict):
--       For ANY dimension `N`, ANY positive constant-row-sum matrix `P` with row sum `R > 0`, and ANY
--       cross-ratio bound `κ = kn/kd >= 1` (`kd^2 * P r j * P s k <= kn^2 * P r k * P s j` for all `j, k < N`):
--       1. `(kn + kd) * (posPartSum P N r s - posPartSumOther P N r s) <= (kn - kd) * R`.
--       2. If there exists at least one pair `(j0 ∈ S_+, k0 ∈ S_-)` with STRICT cross-ratio
--          `kd^2 * P r j0 * P s k0 < kn^2 * P r k0 * P s j0`, then the TV contraction is STRICT:
--          `(kn + kd) * (posPartSum P N r s - posPartSumOther P N r s) < (kn - kd) * R`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeBirkhoffGapV3.hopf_row_tv_contraction` from `src/lean/HypercubeBirkhoffGapV3.lean` (`ARR-2026-1A608PTGTC9XX9JZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean#L204-L322

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem HypercubeBirkhoffGapV3.hopf_row_tv_contraction
    (P : Nat → Nat → Int) (N r s : Nat) (R kn kd : Int)
    (hR : 0 < R) (hkd : 0 < kd) (hk : kd ≤ kn)
    (hpos : ∀ i j, j < N → 0 ≤ P i j)
    (hsumR : sumFin (fun j => P r j) N = R)
    (hsumS : sumFin (fun j => P s j) N = R)
    (hcr : ∀ j k, j < N → k < N → kd * kd * P r j * P s k ≤ kn * kn * P r k * P s j) :
    let x := posPartSum P N r s
    let y := posPartSumOther P N r s
    (kn + kd) * (x - y) ≤ (kn - kd) * R ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P s j0 ≤ P r j0 ∧ P r k0 < P s k0 ∧
        kd * kd * P r j0 * P s k0 < kn * kn * P r k0 * P s j0) →
      (kn + kd) * (x - y) < (kn - kd) * R) := by sorry
