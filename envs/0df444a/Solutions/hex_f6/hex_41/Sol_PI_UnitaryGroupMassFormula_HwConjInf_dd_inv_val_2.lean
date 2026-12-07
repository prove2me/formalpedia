-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.HwConjInf.dd_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:52:56.516488+00:00
-- url     : https://prove2.me/submissions/fab27c8e-fe95-4141-ae62-6373bc4a936c

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
theorem solution {n : ℕ} (c : Fin n → ℤ) (t : ℝ) :
    ((dd c t)⁻¹).val = Matrix.diagonal fun i => Complex.exp (-((c i : ℂ) * t)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
