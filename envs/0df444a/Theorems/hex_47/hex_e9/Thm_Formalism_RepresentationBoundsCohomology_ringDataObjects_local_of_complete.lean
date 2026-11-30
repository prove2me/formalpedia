-- Prove2me | Theorems.hex_47.hex_e9.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_local_of_complete
-- name    : Formalism.RepresentationBoundsCohomology.ringDataObjects.local_of_complete
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:42:53.714366+00:00
-- url     : https://prove2.me/theorems/47e9907b-1b10-4bb5-9d20-465ea6bb4317
-- title:
--   ring Data Objects: local of complete
-- statement:
--   The ring Data Objects construction uses the local of complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SplitExt.lean#L12-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RamifiedBlockRings/RamifiedBlockProofs/SplitExt.lean#L12-L74

import Definitions.hex_53.hex_e4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_ChainFromPrimitiveData
import Definitions.hex_8f.hex_81.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_SpacedProductLowerBound
import Definitions.hex_34.hex_ce.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_SplitExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.ringDataObjects
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.ringDataObjects.local_of_complete (O A : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [CommRing A] [IsDomain A] [Algebra O A]
    [Module.Finite O A] : IsLocalRing A := by sorry
