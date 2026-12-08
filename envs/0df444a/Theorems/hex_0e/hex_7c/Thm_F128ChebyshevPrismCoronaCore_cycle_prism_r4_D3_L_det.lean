-- Prove2me | Theorems.hex_0e.hex_7c.Thm_F128ChebyshevPrismCoronaCore_cycle_prism_r4_D3_L_det
-- name    : F128ChebyshevPrismCoronaCore.cycle_prism_r4_D3_L_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:20:36.786505+00:00
-- url     : https://prove2.me/theorems/0e7c1ad3-d4b6-5592-97f0-bc93fd91456a
-- title:
--   Cycle prism r4 D3 L det: 14. Cycle prism 2x2 core determinant for s=-1, D=3, r=4 equals 45
-- statement:
--   14. Cycle prism 2x2 core determinant for s=-1, D=3, r=4 equals 45.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.cycle_prism_r4_D3_L_det` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L179-L185

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.cycle_prism_r4_D3_L_det :
    let d := (3 : Int)
    let y := d
    let b00 := d + chebS y 1
    let b01 := -(chebS y 2 + 1)
    let b11 := chebS y 3
    b00 * b11 - b01 * b01 = 45 := by sorry
