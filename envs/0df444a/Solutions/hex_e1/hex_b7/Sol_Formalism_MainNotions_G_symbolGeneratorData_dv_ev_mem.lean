-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_ev_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:07:43.493767+00:00
-- url     : https://prove2.me/submissions/8f1c0b86-6032-44a6-949b-00bd96857e7a

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (x y : ℤ) :
    y ∈ evensBefore F x ↔ (x - (r : ℤ) * n' ≤ y ∧ y < x) ∧ posOf n' y ∈ F.TT ∧ Even y := by
  unfold evensBefore
  rw [List.mem_reverse, Finset.mem_sort, Finset.mem_filter, Finset.mem_Ico]
end Formalism.MainNotions.G.symbolGeneratorData
