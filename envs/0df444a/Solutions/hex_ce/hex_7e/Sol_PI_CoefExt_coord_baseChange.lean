-- Prove2me | solution 1 for PI.CoefExt.coord_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:34:39.626447+00:00
-- url     : https://prove2.me/submissions/c4256bb6-b78a-4b3b-ad01-3d64d899c498

import Mathlib
import Definitions.hex_46.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_InvBaseChange
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open PI PI.CoefExt
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W W₂ : Type} [AddCommGroup W] [Module K W]
  [AddCommGroup W₂] [Module K W₂]
namespace PI.CoefExt
theorem _root_.solution {ι : Type} [DecidableEq ι] (b : Module.Basis ι K L) (f : W →ₗ[K] W₂) (x : L ⊗[K] W) :
    equivFinsuppOfBasisLeft b (f.baseChange L x)
      = Finsupp.mapRange f f.map_zero (equivFinsuppOfBasisLeft b x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a w =>
    ext i
    simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    ext i
    simp
end PI.CoefExt
