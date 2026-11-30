-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ext_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:17:15.923707+00:00
-- url     : https://prove2.me/submissions/90305290-21e0-4d38-a735-4e29949deee4

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {ι : Type} [Fintype ι] (c : ι → ℝ) (β : ι → HS L N [⋀^Fin q]→L[ℝ] ℝ) (h : HS L N) :
    ext (∑ x, c x • β x) h = ∑ x, c x • ext (β x) h := by
  ext v
  simp [ext, ContinuousAlternatingMap.sum_apply]
end PositivityTheory.KB.BlockInvariants
