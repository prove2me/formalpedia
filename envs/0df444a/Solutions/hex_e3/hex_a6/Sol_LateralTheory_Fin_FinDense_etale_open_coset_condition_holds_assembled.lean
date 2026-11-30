-- Prove2me | solution 1 for LateralTheory.Fin.FinDense.etale_open_coset_condition_holds_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:04:46.057161+00:00
-- url     : https://prove2.me/submissions/ea069a58-ddd9-4303-b4c2-bacd9cc19ee4

import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Definitions.hex_67.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_FinDensePf
import Definitions.hex_cf.hex_39.Def_Development_EtaleCohomology_DivisorCycles_FinFinDense
import Theorems.hex_b1.hex_04.Thm_LateralTheory_Fin_FinDense_etale_divisibility_chain_of_key
import Theorems.hex_8d.hex_18.Thm_LateralTheory_DivDb_OpenCoset_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinDense
namespace LateralTheory.Fin.FinDense
theorem _root_.solution : LateralTheory.DivDb.OpenCoset := by
  apply LateralTheory.DivDb.OpenCoset_of <;> first | exact etale_divisibility_chain_of_key
end LateralTheory.Fin.FinDense
