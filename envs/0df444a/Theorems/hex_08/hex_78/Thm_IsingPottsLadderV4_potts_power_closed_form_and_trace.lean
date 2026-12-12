-- Prove2me | Theorems.hex_08.hex_78.Thm_IsingPottsLadderV4_potts_power_closed_form_and_trace
-- name    : IsingPottsLadderV4.potts_power_closed_form_and_trace
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:04.499412+00:00
-- url     : https://prove2.me/theorems/0878cb6f-5e76-51a6-a893-72e809ed3512
-- title:
--   Potts power closed form and trace: Theorem 3c (Exact Coupled Closed-Form `n`-th Power Matrix Entries AND Periodic Trace of `q`-State Potts):
-- statement:
--   Theorem 3c (Exact Coupled Closed-Form `n`-th Power Matrix Entries AND Periodic Trace of `q`-State Potts):
--       Directly couples `pottsApplyPow` to the closed-form formulas: for EVERY `q >= 1`, `a, b : Int`, `n : Nat`,
--       and basis vectors `e_j(k) = δ_{k, j}` (`i, j < q`):
--       1. `q * (T_Potts^n)_{i, j} = if i = j then λ_0^n + (q - 1) * λ_1^n else λ_0^n - λ_1^n`!
--       2. Exact periodic partition function trace: `q * ∑_{i<q} (T_Potts^n)_{i, i} = q * (λ_0^n + (q - 1) * λ_1^n)`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.potts_power_closed_form_and_trace` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L676-L780

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.potts_power_closed_form_and_trace (q : Nat) (a b : Int) (n : Nat) :
    (∀ i j, i < q → j < q →
      (q : Int) * pottsApplyPow q a b (fun k => if k = j then 1 else 0) n i =
      if i = j then pottsDiagScaled q a b n else pottsOffScaled q a b n) ∧
    (q : Int) * sumFin (fun i => pottsApplyPow q a b (fun k => if k = i then 1 else 0) n i) q =
      (q : Int) * pottsDiagScaled q a b n := by sorry
