-- Prove2me | Theorems.hex_0d.hex_ca.Thm_LateralTheory_E_LZIdemPowProof_LZIdemPow_of
-- name    : LateralTheory.E.LZIdemPowProof.LZIdemPow_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:07.736694+00:00
-- url     : https://prove2.me/theorems/0dcade05-f56c-50fa-a614-2b11372a70ed
-- title:
--   LZIdem Pow Proof: LZIdem Pow of
-- statement:
--   The LZIdem Pow Proof construction uses the LZIdem Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L52-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MulRightMem.lean#L52-L100

import Definitions.hex_e5.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_NoetherianLocalChartOverlapFiniteComplement
import Definitions.hex_0c.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_MulRightMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemPowProof
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]

theorem LateralTheory.E.LZIdemPowProof.LZIdemPow_of : LateralTheory.E.LZIdemSumNoetherian.LZIdemPow := by sorry
