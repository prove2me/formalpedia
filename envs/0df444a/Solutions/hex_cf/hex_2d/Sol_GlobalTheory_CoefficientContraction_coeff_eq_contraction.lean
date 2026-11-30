-- Prove2me | solution 1 for GlobalTheory.CoefficientContraction.coeff_eq_contraction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:19:42.872957+00:00
-- url     : https://prove2.me/submissions/27d98dbb-e061-431c-91cb-594b4c41df92

import Mathlib
import Definitions.hex_04.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfContractions

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CoefficientContraction
namespace GlobalTheory.CoefficientContraction
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {κ : Type} [DecidableEq κ] (b : Module.Basis κ ℚ W) (i : κ)
    (t : TensorProduct ℚ V W) :
    TensorProduct.equivFinsuppOfBasisRight b t i
      = TensorProduct.rid ℚ V (LinearMap.lTensor V (b.coord i) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
end GlobalTheory.CoefficientContraction
