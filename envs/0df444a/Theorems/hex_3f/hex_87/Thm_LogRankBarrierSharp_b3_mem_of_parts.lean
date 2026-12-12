-- Prove2me | Theorems.hex_3f.hex_87.Thm_LogRankBarrierSharp_b3_mem_of_parts
-- name    : LogRankBarrierSharp.b3_mem_of_parts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:50:13.656867+00:00
-- url     : https://prove2.me/theorems/3f8789ae-e673-5ded-91c0-a9adc1867353
-- title:
--   B3 mem of parts (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.b3_mem_of_parts` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1163-L1167

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.b3_mem_of_parts {p : Nat × Nat × Nat} {s : Int × Int × Int}
    (hp : p ∈ b3Perms) (hs : s ∈ b3Signs) :
    signedPermMat3 p s.1 s.2.1 s.2.2 ∈ b3Group := by sorry
