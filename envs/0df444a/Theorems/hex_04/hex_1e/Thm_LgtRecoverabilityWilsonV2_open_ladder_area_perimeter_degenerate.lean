-- Prove2me | Theorems.hex_04.hex_1e.Thm_LgtRecoverabilityWilsonV2_open_ladder_area_perimeter_degenerate
-- name    : LgtRecoverabilityWilsonV2.open_ladder_area_perimeter_degenerate
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:07:04.755145+00:00
-- url     : https://prove2.me/theorems/041ecde1-6f38-59cc-80f0-ffd6bc031d95
-- title:
--   Open ladder area perimeter degenerate: T2: Height-1 open ladder area-perimeter degeneracy:
-- statement:
--   T2: Height-1 open ladder area-perimeter degeneracy:
--       Every 1 x R Wilson loop has area A = R and perimeter P = 2*R + 2 = 2*A + 2,
--       making area and perimeter linearly degenerate so 2D Creutz ratios cannot be formed.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.open_ladder_area_perimeter_degenerate` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L24-L31

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.open_ladder_area_perimeter_degenerate (R : Nat) :
    let area := R
    let perim := 2 * R + 2
    perim = 2 * area + 2 := by sorry
