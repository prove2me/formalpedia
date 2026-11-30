-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_add_le_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:44:03.353469+00:00
-- url     : https://prove2.me/submissions/e03f7af2-58ef-4690-9767-ac47ef7d5709

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : l2n (fun x ↦ f x + g x) ≤ l2n f + l2n g := by
  have h := eLpNorm_add_le hf.1 hg.1 (p := 2) (μ := volume) one_le_two
  rw [l2n, l2n, l2n, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
end GroundTheory.Automorphic.Sobolev
