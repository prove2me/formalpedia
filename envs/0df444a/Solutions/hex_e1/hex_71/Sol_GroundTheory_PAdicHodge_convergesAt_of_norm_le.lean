-- Prove2me | solution 1 for GroundTheory.PAdicHodge.convergesAt_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:04.491686+00:00
-- url     : https://prove2.me/submissions/07b41e18-a832-4491-b4e6-6b32e6eba6ad

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {a b : ℤ → K} {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ n, ‖a n‖ ≤ ‖b n‖)
    (hb : ConvergesAt b ρ) : ConvergesAt a ρ ∧ gaussNorm a ρ ≤ gaussNorm b ρ := by
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => mul_nonneg (norm_nonneg _) (zpow_pos hρ n).le)
    (fun n => mul_le_mul_of_nonneg_right (h n) (zpow_pos hρ n).le), ?_⟩
  exact gaussNorm_le fun n =>
    (mul_le_mul_of_nonneg_right (h n) (zpow_pos hρ n).le).trans (hb.le_gaussNorm n)
end GroundTheory.PAdicHodge
