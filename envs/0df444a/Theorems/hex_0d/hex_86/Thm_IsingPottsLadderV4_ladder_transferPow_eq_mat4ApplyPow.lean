-- Prove2me | Theorems.hex_0d.hex_86.Thm_IsingPottsLadderV4_ladder_transferPow_eq_mat4ApplyPow
-- name    : IsingPottsLadderV4.ladder_transferPow_eq_mat4ApplyPow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:38:53.181914+00:00
-- url     : https://prove2.me/theorems/0d86a1dd-53d5-5398-b696-7766dd1b955c
-- title:
--   Ladder transfer Pow eq mat4 Apply Pow (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.ladder_transferPow_eq_mat4ApplyPow` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L865-L873

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.ladder_transferPow_eq_mat4ApplyPow (K : Fin 4 → Fin 4 → Int) (g : Fin 4 → Int) (n : Nat) :
    transferPow fin4States K g n = mat4ApplyPow K g n := by sorry
