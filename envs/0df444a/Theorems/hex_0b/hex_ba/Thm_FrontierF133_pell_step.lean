-- Prove2me | Theorems.hex_0b.hex_ba.Thm_FrontierF133_pell_step
-- name    : FrontierF133.pell_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:24:46.580716+00:00
-- url     : https://prove2.me/theorems/0bba55c7-e80e-5057-a0f5-deb96010e9ed
-- title:
--   Pell step (ARR-2026-5AHR0YSZ4A8X88DZ)
-- statement:
--   Formalized theorem `FrontierF133.pell_step` from **Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, and Pell-Lucas Collapse** (`ARR-2026-5AHR0YSZ4A8X88DZ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L48-L62

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.pell_step (a b : Int) :
    (2 * b + a) * (2 * b + a) - 2 * (2 * b + a) * b - b * b = -(b * b - 2 * b * a - a * a) := by sorry
