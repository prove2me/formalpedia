-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.int_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:39:09.007483+00:00
-- url     : https://prove2.me/submissions/a0c92bf4-fdaf-4b85-b331-370fe134c69b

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
open PI.UnitaryDimensionFormula
variable {D : D7} {X : HidaSetting D}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution {S : Subring (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)} {k : ℕ}
    {M : Matrix (Fin k) (Fin k) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)} (h : ∀ i j, M i j ∈ S) (i j : Fin k) :
    M.adjugate i j ∈ S := by
  let M' : Matrix (Fin k) (Fin k) S := fun i j => ⟨M i j, h i j⟩
  have e1 : M = S.subtype.mapMatrix M' := by ext i j; rfl
  rw [e1, ← RingHom.map_adjugate]
  exact ((M'.adjugate) i j).2
end PI.UnitaryDimensionFormula.FrameX
