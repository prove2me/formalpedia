-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Assem.continuous_ofS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:35.237799+00:00
-- url     : https://prove2.me/submissions/ed31994b-ad23-4e57-88fc-3b6765d84cd3

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_c7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_SetLIntegralPreimageMulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL GroundTheory.Automorphic
open scoped ENNReal Pointwise
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Assem
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
omit [NumberField L]
namespace PositivityTheory.KB.MomentRationality.Assem
theorem _root_.solution : Continuous (ofS L N) := by
  refine continuous_pi fun w => ?_
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · change Continuous fun x : Sp L N => ((x w : Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
    exact continuous_subtype_val.comp (continuous_apply w)
  · change Continuous fun x : Sp L N => (((x w)⁻¹ : Matrix.SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
    exact continuous_subtype_val.comp ((continuous_apply w).inv)
end PositivityTheory.KB.MomentRationality.Assem
