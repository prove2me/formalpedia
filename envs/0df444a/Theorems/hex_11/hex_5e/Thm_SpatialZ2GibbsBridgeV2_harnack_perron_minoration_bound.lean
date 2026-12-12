-- Prove2me | Theorems.hex_11.hex_5e.Thm_SpatialZ2GibbsBridgeV2_harnack_perron_minoration_bound
-- name    : SpatialZ2GibbsBridgeV2.harnack_perron_minoration_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:30.302981+00:00
-- url     : https://prove2.me/theorems/115e5b78-cb63-52ab-b02b-c185a471c1d3
-- title:
--   Harnack perron minoration bound
-- statement:
--   Lean Ref. 4.3: Universal Harnack Perron minorization bound (`M(i,j) >= 0` for all `i, j < d`, arbitrary `d >= 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpatialZ2GibbsBridgeV2.harnack_perron_minoration_bound` from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L1244-L1369

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.harnack_perron_minoration_bound (d : Nat) (hd : 0 < d) (K : Nat → Nat → Int)
    (om : Nat → Int) (lam m Mmax : Int)
    (hm : 0 < m)
    (hBounds : ∀ i j, i < d → j < d → m ≤ K i j ∧ K i j ≤ Mmax)
    (hOmPos : ∀ i, i < d → 0 < om i)
    (hEig : ∀ i, i < d → matVec d K om i = lam * om i) :
    d * m ≤ lam ∧
    (∀ i j, i < d → j < d → m * lam * om i * om j ≤ Mmax * Mmax * normSq d om) ∧
    (∀ i j, i < d → j < d → 0 ≤ Mmax * Mmax * normSq d om * K i j - m * m * lam * om i * om j) := by sorry
