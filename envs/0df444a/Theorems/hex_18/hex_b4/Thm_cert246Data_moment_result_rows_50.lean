-- Prove2me | Theorems.hex_18.hex_b4.Thm_cert246Data_moment_result_rows_50
-- name    : cert246Data.moment_result_rows_50
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:16:27.147496+00:00
-- url     : https://prove2.me/theorems/18b4371c-384d-53fd-9782-e0c0cc16d466
-- title:
--   Packed reconstruction and 256-bit predecessor checks for all 272 signature rows
-- statement:
--   With the 25 packed levels of the dimension 50 certificate, the reconstruction and predecessor bound check succeeds for each triangular row $0\leq t<272$. Every row starts at $t(t+1)/2$. The stored pair width is $512$ bits and the predecessor limit is $2^{256}$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/ResultWorkers and Kernel/MomentBound.lean. Regrouped into 272 checks by row.

import Definitions.hex_0c.hex_18.Def_PG246_MomentLevels
import Definitions.hex_1c.hex_b1.Def_PG246_BinomialData
import Definitions.hex_c2.hex_bd.Def_PG246_PairTable
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_result_rows_50 (t : ℕ) (ht : t < 272) :
    (cert246Data.nilResultBoundLevelsCheck 256 7 127 512 13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095 cert246Data.coeffT 24 cert246Data.sigEnc cert246Data.nilLevelShifts cert246Data.nilLevelPmasks cert246Data.nilLevelWidths cert246Data.nilLevelMasks cert246Data.nilLevelTrees cert246Data.pairT t (t + 1) (t * (t + 1) / 2)) = Bool.true := by sorry
