-- Prove2me | solution 1 for LateralTheory.DivDb.GradePf.aeval_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:53:23.269486+00:00
-- url     : https://prove2.me/submissions/80b0796e-55c5-4796-a787-a2a0fddfe0b1

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8e.hex_3e.Def_Development_EtaleCohomology_DivisorCycles_GradePf
import Theorems.hex_75.hex_52.Thm_LateralTheory_DivDb_GradePf_pow_eig

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.GradePf
variable {C : Type} [Field C] {N n : ℕ}
namespace LateralTheory.DivDb.GradePf
theorem _root_.solution (f : Module.End C (Mat C N)) (Z : Mat C N) (c : C) (h : f Z = c • Z) (q : C[X]) :
    aeval f q Z = q.eval c • Z := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, pow_eig f Z c h, smul_smul,
      eval_monomial]
end LateralTheory.DivDb.GradePf
