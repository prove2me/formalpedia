-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_es
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:38.654478+00:00
-- url     : https://prove2.me/submissions/0e49c1f4-5ed5-48e8-9b75-d34792cea669

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_d2.hex_a1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_apply
import Theorems.hex_89.hex_7e.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_eI
import Theorems.hex_be.hex_f5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_epsI_eI
import Theorems.hex_96.hex_d6.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_esI_inj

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
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (a b : Fin r) : Hpk k r (eI k r a) (esI k r b) = if a = b then 1 else 0 := by
  simp only [Hpk_apply, piI_eI, esI_inj, epsI_eI]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]
end PI.UnitaryGroupMassFormula.DLm.NBk
