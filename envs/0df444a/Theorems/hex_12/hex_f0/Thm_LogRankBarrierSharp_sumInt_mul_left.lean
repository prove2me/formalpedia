-- Prove2me | Theorems.hex_12.hex_f0.Thm_LogRankBarrierSharp_sumInt_mul_left
-- name    : LogRankBarrierSharp.sumInt_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:51:05.877534+00:00
-- url     : https://prove2.me/theorems/12f0c1ff-87ee-53d6-8051-c222f378abfd
-- title:
--   Sum Int mul left (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.sumInt_mul_left` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1324-L1330

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.sumInt_mul_left (c : Int) (f : Nat → Int) : ∀ n : Nat,
    c * sumInt n f = sumInt n (fun i => c * f i) := by sorry
