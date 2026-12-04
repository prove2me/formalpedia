-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.idempotent_inv_coprime_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:39:02.044597+00:00
-- url     : https://prove2.me/submissions/57c5b13a-5e7a-4992-8e0b-083df7cfc327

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
variable {X}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) (c : ℕ)
    (hc : Nat.Coprime c X.B.g) :
    ∃ y ∈ IntAf X.B.I.F X.B.I.E, E1 X e * (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * y = E1 X e := by
  have hcop : IsCoprime (c : ℤ) (X.B.g : ℤ) := Nat.isCoprime_iff_coprime.2 hc
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨y, hy, hyE⟩ := hJ X.B.I.F X.B.I.E X.B.g e hE (-(b : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F))
    (neg_mem (intCast_mem _ b))
  refine ⟨(a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * y, mul_mem (intCast_mem _ a) hy, ?_⟩
  have hab' : (a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) =
      1 + (X.B.g : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (-(b : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) := by
    have := congrArg (Int.cast : ℤ → X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) hab
    push_cast at this
    linear_combination this
  calc E1 X e * (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * ((a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * y)
      = E1 X e * ((a : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) * (c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F)) * y := by ring
    _ = E1 X e := by rw [hab']; exact hyE
end PI.UnitaryDimensionFormula.FrameX
