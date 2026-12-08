-- Prove2me | Theorems.hex_21.hex_3f.Thm_F128ChebyshevPrismCoronaCore_cycle_prism_r3_D3_det
-- name    : F128ChebyshevPrismCoronaCore.cycle_prism_r3_D3_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:20:30.26912+00:00
-- url     : https://prove2.me/theorems/213f7771-46a0-5c3c-974f-824dccfd5df3
-- title:
--   Cycle prism r3 D3 det: 13. Cycle prism 2x2 core determinant for s=1, D=3, r=3 equals -20
-- statement:
--   13. Cycle prism 2x2 core determinant for s=1, D=3, r=3 equals -20.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.cycle_prism_r3_D3_det` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L170-L176

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.cycle_prism_r3_D3_det :
    let d := (3 : Int)
    let y := -d
    let b00 := d - chebS y 0
    let b01 := chebS y 1 + 1
    let b11 := -chebS y 2
    b00 * b11 - b01 * b01 = -20 := by sorry
