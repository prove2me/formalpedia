-- Prove2me | solution 1 for PI.SRW.splitRow_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:06:08.773274+00:00
-- url     : https://prove2.me/submissions/0fd14f60-da04-4643-a436-1feb45c3b439

import Mathlib
import Definitions.hex_c4.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SplitRowOf
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_f1.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_Assemble
import Theorems.hex_b2.hex_b2.Thm_PI_SRW_adjoint_action_reduction
import Theorems.hex_1d.hex_0b.Thm_PI_SRW_assembly_reduction
import Theorems.hex_7f.hex_f4.Thm_PI_SRW_coreStep_of
import Theorems.hex_50.hex_69.Thm_PI_SRW_frame_reduction
import Theorems.hex_e8.hex_68.Thm_PI_SRW_splitRow_of
import Theorems.hex_22.hex_cc.Thm_PI_SRW_trace_reduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SRW
namespace PI.SRW
theorem _root_.solution (hi : IsoStep) : PI.SplitRow.SplitRow :=
  splitRow_of (coreStep_of frame_reduction hi assembly_reduction) adjoint_action_reduction trace_reduction
end PI.SRW
