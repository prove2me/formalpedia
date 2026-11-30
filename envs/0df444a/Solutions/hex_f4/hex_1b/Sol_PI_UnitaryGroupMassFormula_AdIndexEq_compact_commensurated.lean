-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.compact_commensurated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:07:18.979443+00:00
-- url     : https://prove2.me/submissions/27b2493f-8250-40e2-b963-84b0b5902ec1

import Definitions.hex_e4.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Commensurated
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_ed.hex_be.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_CommensuratedOfIsOpenIsCompact
import Theorems.hex_93.hex_1d.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_commensurated_of_isOpen_isCompact
import Theorems.hex_04.hex_5d.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_ksub_isOpen
import Theorems.hex_ef.hex_a7.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_ksub_isCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution : KComm := fun I =>
  commensurated_of_isOpen_isCompact _ (ksub_isOpen I) (ksub_isCompact I)
end PI.UnitaryGroupMassFormula.AdIndexEq
