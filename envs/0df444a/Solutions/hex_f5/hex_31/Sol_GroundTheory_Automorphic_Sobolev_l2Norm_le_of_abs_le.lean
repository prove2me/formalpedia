-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.l2Norm_le_of_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:15.980897+00:00
-- url     : https://prove2.me/submissions/0b33bfd9-2fa5-4a98-b193-37dbcd1cc645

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
theorem _root_.solution {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemLp g 2 volume)
    (_hf : AEStronglyMeasurable f volume) (h : ∀ x, |f x| ≤ g x) : l2n f ≤ l2n g := by
  refine ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_real fun x ↦ ?_)
  rw [Real.norm_eq_abs]; exact h x
end GroundTheory.Automorphic.Sobolev
