-- Prove2me | Theorems.hex_30.hex_34.Thm_LateralTheory_Fin_FinDense_etale_frobenius_charpoly_separable
-- name    : LateralTheory.Fin.FinDense.etale_frobenius_charpoly_separable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:38.004194+00:00
-- url     : https://prove2.me/theorems/30344f2d-b293-5522-90e6-b5d72b835640
-- title:
--   Fin Dense: etale frobenius charpoly separable
-- statement:
--   The Fin Dense construction uses the etale frobenius charpoly separable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinFinDense.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinFinDense.lean#L7-L8

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinDense

theorem LateralTheory.Fin.FinDense.etale_frobenius_charpoly_separable : LateralTheory.DivDb.SepPoly := by sorry
