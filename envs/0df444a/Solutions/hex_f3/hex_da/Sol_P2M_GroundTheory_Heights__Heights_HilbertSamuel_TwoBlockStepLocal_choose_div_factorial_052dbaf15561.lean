-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockStepLocal_choose_div_factorial_052dbaf15561
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:34:24.926298+00:00
-- url     : https://prove2.me/submissions/e0b5f4eb-fbe4-417c-8941-292243d1959f

import Mathlib
import Definitions.hex_6a.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockStepLocal
import Definitions.hex_48.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceCycle
import Definitions.hex_b5.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCoeffCycle
import Definitions.hex_2b.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockCycleExpand
import Definitions.hex_3c.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockStepLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepLocal
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepLocal
theorem _root_.solution {D i : ℕ} (hi : i ≤ D) (u : ℝ) :
    (D.choose i : ℝ) * u / (D.factorial : ℝ) = u / ((i.factorial : ℝ) * ((D - i).factorial : ℝ)) := by
  have e : ((D.choose i : ℕ) : ℝ) * (i.factorial : ℝ) * ((D - i).factorial : ℝ) = (D.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h0 : (D.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  have h1 : (i.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((D - i).factorial : ℝ) ≠ 0 := by positivity
  rw [← e]
  field_simp
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockStepLocal
