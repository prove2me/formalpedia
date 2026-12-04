-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.one_sub_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:37:55.002204+00:00
-- url     : https://prove2.me/submissions/563fca58-c08e-4823-b0b4-6206504192f7

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution {e t : Af X.B.I.F} (ht : 1 - e = (X.B.g : Af X.B.I.F) * t) :
    1 - E1 X e = (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * ((1 : X.B.I.E) ⊗ₜ[X.B.I.F] t) := by
  unfold E1
  have h1 : (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) = (1 : X.B.I.E) ⊗ₜ[X.B.I.F] (X.B.g : Af X.B.I.F) := by
    rw [← Algebra.TensorProduct.includeRight_apply, map_natCast]
  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← ht, Algebra.TensorProduct.one_def,
    TensorProduct.tmul_sub]
end PI.UnitaryDimensionFormula.FrameX
