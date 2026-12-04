-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.bv_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:43.38032+00:00
-- url     : https://prove2.me/submissions/9013182d-70c8-4a99-a3d6-87a31f61a8a7

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_80.hex_91.Thm_PI_UnitaryDimensionFormula_FrameX_smul_int_mem
import Theorems.hex_58.hex_64.Thm_PI_UnitaryDimensionFormula_FrameX_Qv_Lf
import Theorems.hex_62.hex_97.Thm_PI_UnitaryDimensionFormula_FrameX_eps_int
import Theorems.hex_bd.hex_28.Thm_PI_UnitaryDimensionFormula_NormCutK_frame_Lf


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
open PI.UnitaryDimensionFormula
variable {D : D7} {X : HidaSetting D}
variable {e : Af X.B.I.F}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution (hJ : IdxDJacE) (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word) (j : Fin D.R.k) : bv e u j ∈ X.B.I.Lf :=
  smul_int_mem (eps_int hE) (Qv_Lf hJ hE u ((frame_Lf X).2.2.2.1 j))
end PI.UnitaryDimensionFormula.FrameX
