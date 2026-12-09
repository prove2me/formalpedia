-- Prove2me | Theorems.hex_25.hex_b2.Thm_SignedBrouwerCore_layer_cake_chebyshev_product
-- name    : SignedBrouwerCore.layer_cake_chebyshev_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:36:10.289923+00:00
-- url     : https://prove2.me/theorems/25b2c1d2-37b8-5a82-9e75-a51ad8a226b6
-- title:
--   Layer cake chebyshev product: Exact Layer-Cake Chebyshev product identity: (k + R)(k - R) + R^2 = k^2
-- statement:
--   Exact Layer-Cake Chebyshev product identity: (k + R)(k - R) + R^2 = k^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.layer_cake_chebyshev_product` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L55-L63

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.layer_cake_chebyshev_product (k R : Nat) (h : R ≤ k) :
    (k + R) * (k - R) + R * R = k * k := by sorry
