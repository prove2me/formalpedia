-- Prove2me | solution 1 for P2M_GlobalTheory_FlagPoly_CoinvTop_pSum_isHomogeneous__9a35060f84f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:14:48.038625+00:00
-- url     : https://prove2.me/submissions/b5bbaf9c-2ce7-4f20-9694-67f77f465b04

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution (τ : ι) (k : ℕ) : (pSum τ k : Pol ι N).IsHomogeneous k := by
  unfold pSum
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_X ℝ (τ, i)).pow k
end GlobalTheory.FlagPoly.CoinvTop
