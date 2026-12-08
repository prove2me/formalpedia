-- Prove2me | solution 3 for ReciprocityTheory.MultiplicativeHeights.TorusLexOrder.continuous_eval_torus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:48:18.224997+00:00
-- url     : https://prove2.me/submissions/d6416e5c-b359-401c-a541-7a3dd520ffac

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_1a.hex_81.Def_ReciprocityTheory_SemistableReduction_TorusLexB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.TorusLexOrder
open MeasureTheory ComplexConjugate
theorem solution {ι : Type} [Fintype ι] (f : MvPolynomial ι ℂ) :
    Continuous (fun θ : ι → ℝ => MvPolynomial.eval (torusPoint θ) f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MvPolynomial.eval; try unfold torusPoint; first | fun_prop | continuity | measurability | simp_all | aesop)
