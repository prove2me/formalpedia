-- Prove2me | Theorems.hex_39.hex_13.Thm_IsingPottsLadderV4_potts_path_sum_identification
-- name    : IsingPottsLadderV4.potts_path_sum_identification
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:39.709338+00:00
-- url     : https://prove2.me/theorems/3913e852-7262-52e8-a590-4a084b8ccd2d
-- title:
--   Potts path sum identification: Theorem 3a (Truly Non-Circular `q^(n+1)` Boltzmann Path-Sum Identification for Arbitrary `q`-State Potts):
-- statement:
--   Theorem 3a (Truly Non-Circular `q^(n+1)` Boltzmann Path-Sum Identification for Arbitrary `q`-State Potts):
--       For EVERY `q`, `a, b : Int`, `n : Nat`, and observables `f, g`, the explicit microscopic sum of
--       `f(σ_0) * g(σ_n) * ∏_{k=0}^{n-1} pottsMat a b σ_k σ_{k+1}` over all `q^(n+1)` spin histories
--       equals `<f, T_Potts^n g>`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.potts_path_sum_identification` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L606-L620

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.potts_path_sum_identification (q : Nat) (a b : Int) (f g : Nat → Int) (n : Nat) :
    microscopicOpenPathSum (natStates q) (pottsMat a b) f g n =
    sumFin (fun s => f s * pottsApplyPow q a b g n s) q := by sorry
