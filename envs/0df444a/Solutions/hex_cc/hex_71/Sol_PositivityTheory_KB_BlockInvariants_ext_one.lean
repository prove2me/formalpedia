-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.ext_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:49:40.878287+00:00
-- url     : https://prove2.me/submissions/2c394913-e8de-4561-aa03-379319ce342a

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_51.hex_3b.Thm_PositivityTheory_KB_BlockInvariants_actL_sec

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
theorem _root_.solution {q : ℕ} {β : HS L N [⋀^Fin q]→L[ℝ] ℝ} (hβ : UInv β) : ext β (one L N).1 = β := by
  have hu := hβ (sec (one L N).1) (actL_sec (one L N).2)
  ext v
  have := congrArg (fun f => f v) hu
  simpa [ext, Function.comp_def] using this
end PositivityTheory.KB.BlockInvariants
