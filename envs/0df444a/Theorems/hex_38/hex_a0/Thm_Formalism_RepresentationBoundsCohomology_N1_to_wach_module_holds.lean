-- Prove2me | Theorems.hex_38.hex_a0.Thm_Formalism_RepresentationBoundsCohomology_N1_to_wach_module_holds
-- name    : Formalism.RepresentationBoundsCohomology.N1.to_wach_module_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:43:50.696483+00:00
-- url     : https://prove2.me/theorems/38a0a175-0d98-5b7c-9ee5-40d8eeab656f
-- title:
--   N1: to wach module holds
-- statement:
--   The N1 construction uses the to wach module holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/ToWachModuleHolds.lean#L11-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/ToWachModuleHolds.lean#L11-L104

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_51.hex_4b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ToWachModuleHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset

theorem Formalism.RepresentationBoundsCohomology.N1.to_wach_module_holds : ToWach := by sorry
