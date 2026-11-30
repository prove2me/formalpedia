-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas.zInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:50:56.368971+00:00
-- url     : https://prove2.me/submissions/50fb2685-69bb-419a-a24c-7296fbff162d

import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
import Definitions.hex_98.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSplit
import Theorems.hex_2f.hex_e6.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_cat_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
theorem _root_.solution : ZInv := by
  intro P Q _ _ pr n a c b hn hb g x y
  simp only [zz, map_mul]
  rw [cat_mul hn]
  exact hb (pr g) _
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
