-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.coe_ofS_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:32:36.470667+00:00
-- url     : https://prove2.me/submissions/cb0d0d21-e4d0-45da-8ed9-c02d7845fe41

import Definitions.hex_59.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_OverlapG
import Definitions.hex_95.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_UnfoldM
import Definitions.hex_78.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_Unfold
import Theorems.hex_03.hex_d1.Thm_PositivityTheory_KB_LocalOverlapAverage_ofS_apply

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
open scoped ENNReal NNReal ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.LocalOverlapAverage
theorem _root_.solution (s : Sp L N) (w : InfinitePlace L) :
    (((ofS L N s w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (((s w)⁻¹ : SpecialLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [ofS_apply, ← map_inv]; rfl
end PositivityTheory.KB.LocalOverlapAverage
