-- Prove2me | Theorems.hex_12.hex_90.Thm_GlobalTheory_Semicont_preservesKernel_of_comp_comp_eq
-- name    : GlobalTheory.Semicont.preservesKernel_of_comp_comp_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:45:50.139839+00:00
-- url     : https://prove2.me/theorems/1290e84c-e515-53cf-8f21-e7ed593b936c
-- title:
--   Semicont: preserves Kernel of comp comp eq
-- statement:
--   The Semicont construction uses the preserves Kernel of comp comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L374-L387
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ProjectiveOfIsLocallyConstantFinrankFiber.lean#L374-L387

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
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

theorem GlobalTheory.Semicont.preservesKernel_of_comp_comp_eq {X Y : C} (g : X ⟶ Y) [HasKernel g] (s : Y ⟶ X)
    (hs : g ≫ s ≫ g = g) : PreservesLimit (parallelPair g 0) F := by sorry
