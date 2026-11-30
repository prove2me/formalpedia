-- Prove2me | solution 1 for PI.n_measure_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:31:48.251834+00:00
-- url     : https://prove2.me/submissions/2012b085-e89f-47d8-ad24-a941c5b861d5

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_2e.hex_f5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_MeasureContractionFormula
import Definitions.hex_fa.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NMeasInv
import Theorems.hex_4d.hex_35.Thm_PI_NMeasInv_UnitaryGroupMassFormula_measure_contraction_formula
import Theorems.hex_f8.hex_ba.Thm_PI_NMeasInv_UnitaryGroupMassFormula_nMeasInv_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI
namespace PI
theorem _root_.solution : PI.NMeasInv.Target :=
  PI.NMeasInv.UnitaryGroupMassFormula.nMeasInv_of PI.NMeasInv.UnitaryGroupMassFormula.measure_contraction_formula
end PI
