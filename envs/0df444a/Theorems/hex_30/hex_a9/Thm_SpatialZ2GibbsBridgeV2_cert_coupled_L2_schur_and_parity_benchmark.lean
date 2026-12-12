-- Prove2me | Theorems.hex_30.hex_a9.Thm_SpatialZ2GibbsBridgeV2_cert_coupled_L2_schur_and_parity_benchmark
-- name    : SpatialZ2GibbsBridgeV2.cert_coupled_L2_schur_and_parity_benchmark
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:50:37.693476+00:00
-- url     : https://prove2.me/theorems/30a9951f-de3f-542c-beae-cac18dec0ba2
-- title:
--   Cert coupled L2 schur and parity benchmark
-- statement:
--   Cert C3: Concrete L=2 coupled `(3,1,2)` (`1..144`, `20735/20736`, parity det) & decoupled `(3,1,1)` (`80/81`, full spectrum).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialZ2GibbsBridgeV2.cert_coupled_L2_schur_and_parity_benchmark` from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L1563-L1582

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.cert_coupled_L2_schur_and_parity_benchmark :
    let KtCoupled := dressedKernel (l2ClearedDressing 2) (l2IsingKernel 3 1)
    let KtDecoupled := dressedKernel (l2ClearedDressing 1) (l2IsingKernel 3 1)
    -- 1. Coupled (3,1,2) cleared by g^2=4: entry bounds 1 <= Kt <= 144 matching m_min=1/4, M_max=36
    (∀ i, i < 4 → ∀ j, j < 4 → 1 ≤ KtCoupled i j ∧ KtCoupled i j ≤ 144) ∧
    -- Constructive Schur contraction: 1 - (1/144)^2 = 20735/20736 < 1
    ((144 * 144 - 1 : Int) = 20735 ∧ (20735 : Int) < 20736) ∧
    -- Parity determinant & Perron polynomial bracket: 163 < lam0_cl < 164 on Tr=170, det=1024
    ((160 * 10 - 24 * 24 : Int) = (9 - 1) * (9 - 1) * 16) ∧
    ((163 * 163 - 170 * 163 + 1024 : Int) < 0 ∧ (164 * 164 - 170 * 164 + 1024 : Int) > 0) ∧
    -- 2. Decoupled (3,1,1): entry bounds 1 <= Kt <= 9, Schur = 80/81, full exact eigenvectors (16, 4, 8, 8)
    (∀ i, i < 4 → ∀ j, j < 4 → 1 ≤ KtDecoupled i j ∧ KtDecoupled i j ≤ 9) ∧
    ((9 * 9 - 1 : Int) = 80 ∧ (80 : Int) < 81) ∧
    (∀ i, i < 4 →
      matVec 4 KtDecoupled (fun k => l2Ep1 k + l2Ep2 k) i = 16 * (l2Ep1 i + l2Ep2 i) ∧
      matVec 4 KtDecoupled (fun k => l2Ep1 k - l2Ep2 k) i = 4 * (l2Ep1 i - l2Ep2 i) ∧
      matVec 4 KtDecoupled l2Em1 i = 8 * l2Em1 i ∧
      matVec 4 KtDecoupled l2Em2 i = 8 * l2Em2 i) := by sorry
