-- Prove2me | solution 2 for PI.DatumBlockEigen.Unit.map_liftO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:11.570902+00:00
-- url     : https://prove2.me/submissions/bf88dd6d-8771-4ef2-9013-8cfbbb66103e

import Mathlib
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_f1.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BlockEigenvalues_IsIntInvOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.DatumBlockEigen PI.DatumBlockEigen.Unit
variable {F : Type} [Field F] (O : Subring F) (ϖ : F)
theorem solution {m n : Type} (N : Matrix m n F) (h : ∀ i j, N i j ∈ O) :
    (liftO O N h).map O.subtype = N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
