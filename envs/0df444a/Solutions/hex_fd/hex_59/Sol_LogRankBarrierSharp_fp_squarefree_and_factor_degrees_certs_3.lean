-- Prove2me | solution 3 for LogRankBarrierSharp.fp_squarefree_and_factor_degrees_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:59.695997+00:00
-- url     : https://prove2.me/submissions/0406b7b1-3833-4451-9e45-05c6b1024c7f

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    -- 1. Lehmer L_10 mod 2: squarefree + 5+5
    fpSquarefree 2 (polyOfInt 2 polyL10) = true ∧
    ([1, 2, 3, 4, 5].map (fun k => fpFrobGcdDeg 2 k (polyOfInt 2 polyL10)) = [0, 0, 0, 0, 10]) ∧
    -- 2. Lehmer L_10 mod 3: squarefree + 2+8
    fpSquarefree 3 (polyOfInt 3 polyL10) = true ∧
    ([1, 2, 3, 4, 5].map (fun k => fpFrobGcdDeg 3 k (polyOfInt 3 polyL10)) = [0, 2, 0, 2, 0]) ∧
    -- 3. Salem S_6 mod 2: squarefree + 2+4
    fpSquarefree 2 (polyOfInt 2 polyS6) = true ∧
    ([1, 2, 3].map (fun k => fpFrobGcdDeg 2 k (polyOfInt 2 polyS6)) = [0, 2, 0]) ∧
    -- 4. Salem S_6 mod 3: squarefree + 3+3
    fpSquarefree 3 (polyOfInt 3 polyS6) = true ∧
    ([1, 2, 3].map (fun k => fpFrobGcdDeg 3 k (polyOfInt 3 polyS6)) = [0, 0, 6]) ∧
    -- 5. Salem S_4 mod 2: squarefree + irreducible (Rabin)
    fpSquarefree 2 (polyOfInt 2 polyS4) = true ∧
    fpFrobGcdDeg 2 2 (polyOfInt 2 polyS4) = 0 ∧
    fpPowXMod 2 16 (polyOfInt 2 polyS4) = [0, 1] ∧
    -- 6. Non-unit P_2 mod 3 and mod 7: squarefree + irreducible (Rabin)
    fpSquarefree 3 (polyOfInt 3 polyP2) = true ∧
    fpFrobGcdDeg 3 2 (polyOfInt 3 polyP2) = 0 ∧
    fpPowXMod 3 81 (polyOfInt 3 polyP2) = [0, 1] ∧
    fpSquarefree 7 (polyOfInt 7 polyP2) = true ∧
    fpFrobGcdDeg 7 2 (polyOfInt 7 polyP2) = 0 ∧
    fpPowXMod 7 2401 (polyOfInt 7 polyP2) = [0, 1] ∧
    -- 7. Base D_4 quartic x^4 - 13x^2 + 11 mod 3: squarefree + irreducible
    fpSquarefree 3 (polyOfInt 3 polyF4) = true ∧
    fpFrobGcdDeg 3 2 (polyOfInt 3 polyF4) = 0 ∧
    fpPowXMod 3 81 (polyOfInt 3 polyF4) = [0, 1] ∧
    -- 8. Base S_3 cubics g_3 mod 2 and f_3 mod 3: squarefree + irreducible
    fpSquarefree 2 (polyOfInt 2 polyG3) = true ∧
    fpFrobGcdDeg 2 1 (polyOfInt 2 polyG3) = 0 ∧
    fpPowXMod 2 8 (polyOfInt 2 polyG3) = [0, 1] ∧
    fpSquarefree 3 (polyOfInt 3 polyF3) = true ∧
    fpFrobGcdDeg 3 1 (polyOfInt 3 polyF3) = 0 ∧
    fpPowXMod 3 27 (polyOfInt 3 polyF3) = [0, 1] := by
  first | rfl | decide
