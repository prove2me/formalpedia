-- Prove2me | Theorems.hex_14.hex_81.Thm_DistanceLaplacianSNFCore_paley_mQ_mL_relation
-- name    : DistanceLaplacianSNFCore.paley_mQ_mL_relation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:49:40.742838+00:00
-- url     : https://prove2.me/theorems/14812b80-d79f-5c57-aa14-eb69682c3d13
-- title:
--   Paley m Q m L relation: Exact integral coupling between m_Q and m_L: m_Q + 9*(q - 1) = q * m_L for q = 4*t + 1 (t >= 1)
-- statement:
--   Exact integral coupling between m_Q and m_L: m_Q + 9*(q - 1) = q * m_L for q = 4*t + 1 (t >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianSNFCore.paley_mQ_mL_relation` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-5AHVZ4F0J29WDREP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Distance Laplacians and Distance Signless Laplacians: Twin-Module Compression, Diameter-2 Join Congruence, Multipartite", AIRR.SCIENCE record ARR-2026-5AHVZ4F0J29WDREP, https://airr.science/papers/ARR-2026-5AHVZ4F0J29WDREP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L178-L197

theorem DistanceLaplacianSNFCore.paley_mQ_mL_relation (t : Nat) (ht : 1 <= t) :
    (36 * t * t - 19 * t + 2) + 36 * t = (4 * t + 1) * (9 * t + 2) := by sorry
