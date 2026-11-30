-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.unipotent_block_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:46:22.931464+00:00
-- url     : https://prove2.me/submissions/4192d2e8-7fb7-479c-b92f-7db6a5ec86f3

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_11.hex_88.Thm_PI_UnitaryGroupMassFormula_DLm_unipotentBlock_mem
import Theorems.hex_d9.hex_97.Thm_PI_UnitaryGroupMassFormula_DLm_unipotent_eq_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
namespace PI.UnitaryGroupMassFormula.DLm
theorem _root_.solution : UnipotentBlockCoordinates := by
  intro k r z hz
  exact ⟨unipotent_eq_block k r z hz, unipotentBlock_mem k r z hz⟩
end PI.UnitaryGroupMassFormula.DLm
