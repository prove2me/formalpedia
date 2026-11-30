-- Prove2me | solution 1 for QEC.Distillation.BK05T.tTwirlChannel_eq_diagonalInput_of_inputError
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T04:23:03.576229+00:00
-- url     : https://prove2.me/submissions/66c3aeee-7e89-49f6-ad42-a04836648059

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
import Theorems.hex_c5.hex_1e.Thm_QEC_Distillation_BK05T_tTwirlChannel_mapDensity
import Theorems.hex_9d.hex_8a.Thm_QEC_Distillation_BK05T_tTwirl_eq_diagonalInput_of_inputError

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic
open scoped BigOperators
namespace QEC.Distillation.BK05T
theorem _root_.solution
    (rho : DensityOperator QubitSpace)
    (hzero : 0 ≤ tInputError rho) (hone : tInputError rho ≤ 1) :
    tTwirlChannel.mapDensity rho =
      tDiagonalInput (tInputError rho) hzero hone := by
  rw [tTwirlChannel_mapDensity,
    tTwirl_eq_diagonalInput_of_inputError rho hzero hone]
end QEC.Distillation.BK05T
