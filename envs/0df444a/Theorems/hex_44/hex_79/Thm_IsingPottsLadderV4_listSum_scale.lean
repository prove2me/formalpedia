-- Prove2me | Theorems.hex_44.hex_79.Thm_IsingPottsLadderV4_listSum_scale
-- name    : IsingPottsLadderV4.listSum_scale
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:00.817084+00:00
-- url     : https://prove2.me/theorems/4479f7bb-bced-5b33-adf0-23d4a176f9be
-- title:
--   List Sum scale (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.listSum_scale` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L118-L122

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.listSum_scale {α : Type} (c : Int) (f : α → Int) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by sorry
