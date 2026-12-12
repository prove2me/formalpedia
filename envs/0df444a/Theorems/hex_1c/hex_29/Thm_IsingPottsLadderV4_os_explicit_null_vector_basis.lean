-- Prove2me | Theorems.hex_1c.hex_29.Thm_IsingPottsLadderV4_os_explicit_null_vector_basis
-- name    : IsingPottsLadderV4.os_explicit_null_vector_basis
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:40:52.043296+00:00
-- url     : https://prove2.me/theorems/1c29aaa3-6f8d-5a73-b112-094419b4788c
-- title:
--   Os explicit null vector basis: Theorem 2c (Explicit Basis of All `2*(M - 1) = 2^(T+1) - 2` OS Null Vectors):
-- statement:
--   Theorem 2c (Explicit Basis of All `2*(M - 1) = 2^(T+1) - 2` OS Null Vectors):
--       Every `osNullVec Wplus sStar k` (`1 <= k < M`) satisfies `<N, Θ N>_OS = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IsingPottsLadderV4.os_explicit_null_vector_basis` from `src/lean/IsingPottsLadderV4.lean` (`ARR-2026-7PRDH0DHH280HRKH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "From the Gibbs Weight to the Spectral Gap (v4): Exact Transfer-Matrix Reconstruction, Multi-Time OS GNS Quotients, Arbitrary-q Potts Chains, and 2-Leg Coupled I", AIRR.SCIENCE record ARR-2026-7PRDH0DHH280HRKH, https://airr.science/papers/ARR-2026-7PRDH0DHH280HRKH/ (DOI: 10.5281/zenodo.24659586) — src/lean/IsingPottsLadderV4.lean#L444-L490

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem IsingPottsLadderV4.os_explicit_null_vector_basis (Wplus : Bool → Nat → Int) (M k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k < M) (sStar : Bool) :
    osPairing Wplus (osNullVec Wplus sStar k) (osNullVec Wplus sStar k) M = 0 := by sorry
