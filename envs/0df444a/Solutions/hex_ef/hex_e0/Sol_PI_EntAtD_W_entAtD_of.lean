-- Prove2me | solution 1 for PI.EntAtD.W.entAtD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:06:03.072812+00:00
-- url     : https://prove2.me/submissions/b3c09c12-440c-4298-934e-4419e1bfbb88

import Mathlib
import Definitions.hex_82.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_CardCellsEqSumRowLen
import Definitions.hex_f4.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_CoreTermLe
import Definitions.hex_d9.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Expand
import Definitions.hex_86.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_Vanish
import Definitions.hex_ca.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_HeartPderivMinor
import Definitions.hex_a0.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_EntAtDOf
import Theorems.hex_ba.hex_62.Thm_PI_EntAtD_W_core_of
import Theorems.hex_e6.hex_7c.Thm_PI_EntAtD_W_entAtD_of_core
import Theorems.hex_95.hex_04.Thm_PI_EntAtD_W_expand_of
import Theorems.hex_3c.hex_3b.Thm_PI_EntAtD_W_lapZero_of
import Theorems.hex_36.hex_5b.Thm_PI_EntAtD_W_vanish_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD
namespace PI.EntAtD.W
theorem _root_.solution (hX : PExpCoeff) (hB : PBridge) (hC : PLapComm) (hM : PMinorAff) (hS : PSDegMul)
    (hF : PLapForms) : PI.EntAtD.EntAtD :=
  entAtD_of_core (core_of (expand_of hX) (vanish_of hB hC (lapZero_of hM hS hF)))
end PI.EntAtD.W
