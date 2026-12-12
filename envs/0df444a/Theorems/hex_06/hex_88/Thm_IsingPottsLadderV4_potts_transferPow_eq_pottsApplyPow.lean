-- Prove2me | Theorems.hex_06.hex_88.Thm_IsingPottsLadderV4_potts_transferPow_eq_pottsApplyPow
-- name    : IsingPottsLadderV4.potts_transferPow_eq_pottsApplyPow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:22.059896+00:00
-- url     : https://prove2.me/theorems/0688ea05-cd30-55f0-bf67-995c97973f5c
-- title:
--   Potts transfer Pow eq potts Apply Pow (ARR-2026-7PRDH0DHH280HRKH)
-- statement:
--   Formalized theorem `IsingPottsLadderV4.potts_transferPow_eq_pottsApplyPow` from **From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled Ising Ladders** (`ARR-2026-7PRDH0DHH280HRKH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L597-L604

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.potts_transferPow_eq_pottsApplyPow (q : Nat) (a b : Int) (g : Nat → Int) (n : Nat) :
    transferPow (natStates q) (pottsMat a b) g n = pottsApplyPow q a b g n := by sorry
