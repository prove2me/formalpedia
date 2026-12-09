-- Prove2me | Theorems.hex_04.hex_ab.Thm_FrontierF133_mobius_odd_dist_perron_even
-- name    : FrontierF133.mobius_odd_dist_perron_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:29.820905+00:00
-- url     : https://prove2.me/theorems/04ab0988-7b93-53d8-a408-8a429d817d3d
-- title:
--   Mobius odd dist perron even: 16. Mobius odd-distance Perron divisor parity: (n + 1)^2 - 2 is even for odd n
-- statement:
--   16. Mobius odd-distance Perron divisor parity: (n + 1)^2 - 2 is even for odd n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.mobius_odd_dist_perron_even` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L179-L186

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.mobius_odd_dist_perron_even (k : Nat) :
    ((2 * k + 2) * (2 * k + 2) - 2) % 2 = 0 := by sorry
