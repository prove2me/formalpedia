-- Prove2me | solution 2 for GlobalTheory.T.metric_scalarPoincareWeight_eq_two_mul_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:53.178146+00:00
-- url     : https://prove2.me/submissions/3f808782-98c5-400c-a84c-3e8210214e32

import Mathlib
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotential
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_6d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotentialStatement
import Theorems.hex_a3.hex_8e.Thm_GlobalTheory_ScalarPoin_phla_laS_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ (k : ℕ) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)), z ∈ OmF X x0 → phla X (laS X k) (cpt X x0 z) = 2 * (k : ℝ) * rhF X x0 z := by
  first | exact @GlobalTheory.ScalarPoin.phla_laS_cpt | exact GlobalTheory.ScalarPoin.phla_laS_cpt | (intros; apply GlobalTheory.ScalarPoin.phla_laS_cpt <;> assumption)
end _root_.GlobalTheory.T
