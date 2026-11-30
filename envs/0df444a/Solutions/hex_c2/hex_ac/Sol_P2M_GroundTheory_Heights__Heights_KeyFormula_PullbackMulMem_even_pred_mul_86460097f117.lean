-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_PullbackMulMem_even_pred_mul_86460097f117
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:44:13.934059+00:00
-- url     : https://prove2.me/submissions/2c61e4b3-6fd7-4750-925f-454f20ba902c

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_ed.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PPullbackMulMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix Real
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
namespace GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
theorem _root_.solution (m : ℕ) : ∃ r : ℤ, ((m : ℂ) - 1) * m = r + r := by
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self ((m : ℤ) - 1)
  have h : ((m : ℤ) - 1) * m = r + r := by simpa using hr
  exact ⟨r, by exact_mod_cast h⟩
end GroundTheory.Heights₂.Heights.KeyFormula.PullbackMulMem
