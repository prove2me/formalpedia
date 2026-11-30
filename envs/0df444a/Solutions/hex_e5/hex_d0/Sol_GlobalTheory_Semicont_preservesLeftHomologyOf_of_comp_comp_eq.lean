-- Prove2me | solution 1 for GlobalTheory.Semicont.preservesLeftHomologyOf_of_comp_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:09:15.907289+00:00
-- url     : https://prove2.me/submissions/056900ca-0dbc-4a31-b0c2-fca324992a04

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_12.hex_90.Thm_GlobalTheory_Semicont_preservesKernel_of_comp_comp_eq
import Theorems.hex_96.hex_95.Thm_GlobalTheory_Semicont_preservesCokernel_of_comp_comp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]
namespace GlobalTheory.Semicont
theorem _root_.solution (S : ShortComplex C) (u : S.X₂ ⟶ S.X₁)
    (hu : S.f ≫ u ≫ S.f = S.f) (s : S.X₃ ⟶ S.X₂) (hs : S.g ≫ s ≫ S.g = S.g) :
    F.PreservesLeftHomologyOf S := by
  refine ⟨fun h => ?_⟩
  have : HasKernel S.g := ⟨⟨_, h.hi⟩⟩
  have : HasCokernel h.f' := ⟨⟨_, h.hπ'⟩⟩
  exact ⟨preservesKernel_of_comp_comp_eq F _ s hs,
    preservesCokernel_of_comp_comp_eq F _ (h.i ≫ u) (by simp [← cancel_mono h.i, hu])⟩
end GlobalTheory.Semicont
