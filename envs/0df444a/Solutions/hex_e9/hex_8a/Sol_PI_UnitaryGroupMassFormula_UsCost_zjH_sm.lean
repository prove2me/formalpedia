-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UsCost.zjH_sm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:57.272943+00:00
-- url     : https://prove2.me/submissions/f70fa4fb-4631-4532-9823-1fd60217c6ba

import Definitions.hex_2e.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_LetterSize
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_ad.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCost_Smooth
import Theorems.hex_75.hex_7d.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_mul
import Theorems.hex_40.hex_89.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_fromBlocks
import Theorems.hex_cb.hex_1d.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_reindex
import Theorems.hex_5d.hex_b2.Thm_PI_UnitaryGroupMassFormula_UsCost_sm_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UsCost
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞} {x₀ : X}
variable {k p s ρ : ℕ} {σ : Equiv.Perm (Fin p)} {d : Fin p → ℂ}
namespace PI.UnitaryGroupMassFormula.UsCost
theorem _root_.solution (η : XiH p s σ) (Z : G.Mat s) : ContDiffAt ℝ n (fun Z' : G.Mat s => ZjH σ d η Z') Z := by
  simp only [ZjH, Zj, blk2]
  refine sm_mul (sm_mul contDiffAt_const ?_) contDiffAt_const
  exact sm_reindex _ _ (sm_fromBlocks contDiffAt_const contDiffAt_const contDiffAt_const (sm_of Z))
end PI.UnitaryGroupMassFormula.UsCost
