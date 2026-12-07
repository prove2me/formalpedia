-- Prove2me | solution 2 for PI.StabSplit.Ym_col
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:12:36.53378+00:00
-- url     : https://prove2.me/submissions/09fedd7c-9c57-4f6c-840e-2f122bc87bd5

import Definitions.hex_d3.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_SubFlag
import Definitions.hex_a1.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_PrjMulVecOfL
import Definitions.hex_66.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_UnitR
import Definitions.hex_0e.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_MulVecColOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.StabSplit
theorem solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : B.Mat k r) (j) :
    (fun i => Ym k r z z' γ i j) = gramVec k r z z' γ j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
