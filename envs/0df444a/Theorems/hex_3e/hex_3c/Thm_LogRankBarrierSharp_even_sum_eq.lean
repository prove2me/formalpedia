-- Prove2me | Theorems.hex_3e.hex_3c.Thm_LogRankBarrierSharp_even_sum_eq
-- name    : LogRankBarrierSharp.even_sum_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:53:02.674982+00:00
-- url     : https://prove2.me/theorems/3e3c1062-c645-5043-b6b0-fdb2b287ed2a
-- title:
--   Even sum eq (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.even_sum_eq` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1400-L1428

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.even_sum_eq (k : Nat) (c : Int) (a : Nat → Int) :
    ∀ t : Nat, t ≤ k →
      a (2 * (k - t)) + c * quadQuot k c a (2 * (k - t)) =
      sumInt (t + 1) (fun j => a (2 * (k - t + j)) * c ^ j) := by sorry
