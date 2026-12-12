-- Prove2me | Theorems.hex_1c.hex_5e.Thm_IsingPottsLadderV4_listSum_map
-- name    : IsingPottsLadderV4.listSum_map
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:37:54.76645+00:00
-- url     : https://prove2.me/theorems/1c5e70d8-9219-5cd5-bf1b-b4e06540569a
-- title:
--   List Sum map (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.listSum_map` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L112-L116

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.listSum_map {α β : Type} (f : β → Int) (g : α → β) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by sorry
