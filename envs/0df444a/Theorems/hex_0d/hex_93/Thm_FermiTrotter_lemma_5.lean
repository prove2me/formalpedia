-- Prove2me | Theorems.hex_0d.hex_93.Thm_FermiTrotter_lemma_5
-- name    : FermiTrotter.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:29.787669+00:00
-- url     : https://prove2.me/theorems/0d93b82b-781a-58a1-adda-bd6474b5d452
-- title:
--   Lemma 5 — $v^Twv\le\max_i\sum_jw_{ij}$ for symmetric nonnegative $w$ and unit $v$
-- statement:
--   For every real symmetric $k\times k$ matrix $w$ with nonnegative entries and every real vector $v$ with $\sum_iv_i^2=1$, $\sum_{i,j}w_{i,j}v_iv_j\le\max_i\sum_jw_{i,j}$ (Eq. (116)).
--
--   Differences from the source:
--   - encoding: max_i over i = 1, …, k → ⨆ i over Fin k (k ≥ 1 is forced by the unit-vector hypothesis); reason: for k = 0 the hypothesis Σ v_i² = 1 cannot hold
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Lemma 5 (p. 29)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Lemma 5** (p. 29). For a real symmetric `w ∈ ℝ^{k×k}` with nonnegative entries and a real
unit vector `v ∈ ℝ^k`, `Σ_{i,j} w_{i,j} v_i v_j ≤ max_i Σ_j w_{i,j}` (Eq. (116)). -/
theorem lemma_5 (k : ℕ) (w : Matrix (Fin k) (Fin k) ℝ) (hsymm : wᵀ = w)
    (hnonneg : ∀ i j, 0 ≤ w i j) (v : Fin k → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, w i j * v i * v j ≤ ⨆ i, ∑ j, w i j := by sorry

end FermiTrotter
