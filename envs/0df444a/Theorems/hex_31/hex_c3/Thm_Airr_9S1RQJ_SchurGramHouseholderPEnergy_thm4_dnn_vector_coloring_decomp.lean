-- Prove2me | Theorems.hex_31.hex_c3.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm4_dnn_vector_coloring_decomp
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:23.00509+00:00
-- url     : https://prove2.me/theorems/31c3cde5-ff85-5b70-985d-9ec8d9c5276c
-- title:
--   Thm4 dnn vector coloring decomp: **Theorem 4(c) (Exact Doubly Nonnegative Decomposition for Vector Coloring — Fully Homogenized):**
-- statement:
--   **Theorem 4(c) (Exact Doubly Nonnegative Decomposition for Vector Coloring — Fully Homogenized):**
--   For any rational `t = N/D > 1` (`0 < D < N`) and rational Gram entries `m/Q` (`0 < Q`),
--   with `(N - D) * M_edge ≤ -D * Q` (i.e., `M_{ij} ≤ -1/(t-1)`) and `M_nonedge ≤ Q` (i.e., `M_{ij} ≤ 1`):
--   1. Diagonal entry: `(N - D) * Q - (N - D) * Q = 0`.
--   2. Edge entry: `0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge`.
--   3. Non-edge entry: `0 ≤ (N - D) * Q - (N - D) * M_nonedge`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L705-L727

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dnn_vector_coloring_decomp (N D Q M_edge M_nonedge : Int)
    (_hD : 0 < D) (hDN : D < N) (hQ : 0 < Q)
    (hedge : (N - D) * M_edge ≤ -D * Q)
    (hnon : M_nonedge ≤ Q) :
    (N - D) * Q - (N - D) * Q = 0 ∧
    0 ≤ (N - D) * Q - N * Q - (N - D) * M_edge ∧
    0 ≤ (N - D) * Q - (N - D) * M_nonedge := by sorry
