-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.QmBorderFull.comp_skip1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:51:40.750565+00:00
-- url     : https://prove2.me/submissions/06d19ad0-9d5a-4a99-bb41-068e64a9bf6c

import Definitions.hex_2c.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderMinorRotation_Development
import Definitions.hex_0d.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderMinorRotation_SkipOneEqSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderFull
open PI
theorem solution {α : Type*} {t : ℕ} (f : Fin (t + 1) → α) (p : Fin (t + 1)) :
    f ∘ skip1 p = f ∘ p.succAbove := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
