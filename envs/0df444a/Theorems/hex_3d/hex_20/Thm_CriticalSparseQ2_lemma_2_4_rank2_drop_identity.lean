-- Prove2me | Theorems.hex_3d.hex_20.Thm_CriticalSparseQ2_lemma_2_4_rank2_drop_identity
-- name    : CriticalSparseQ2.lemma_2_4_rank2_drop_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:39.33219+00:00
-- url     : https://prove2.me/theorems/3d20e6b5-5931-5d1d-8501-ec044799c838
-- title:
--   Lemma 2 4 rank2 drop identity: **Lemma 2.4 (Closed-Form Rank-2 Spectral-Drop 3×3 Matrix Congruence):**
-- statement:
--   **Lemma 2.4 (Closed-Form Rank-2 Spectral-Drop 3×3 Matrix Congruence):**
--       For `G_0` with diagonal `g_ii = r_i^2 - w_i^2` (`g_i + w_i^2 = r_i^2`) and off-diagonal `-w_i w_j`,
--       clearing denominators by `P = r1 * r2 * r3` proves `(D_scaled G_0 D_scaled)_{ij} = P^2 δ_{ij} - u_i u_j`
--       identically across all 9 entries `i, j : Fin 3`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_4_rank2_drop_identity` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L425-L513

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_4_rank2_drop_identity (g1 g2 g3 w1 w2 w3 r1 r2 r3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3) :
    ∀ i j : Fin 3,
      dScaled r1 r2 r3 i * g0Mat g1 g2 g3 w1 w2 w3 i j * dScaled r1 r2 r3 j =
        (if i = j then (r1 * r2 * r3) * (r1 * r2 * r3) else 0) -
        uScaled w1 w2 w3 r1 r2 r3 i * uScaled w1 w2 w3 r1 r2 r3 j := by sorry
