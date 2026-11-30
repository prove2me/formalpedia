-- Prove2me | Theorems.hex_09.hex_62.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_two_global
-- name    : Formalism.RepresentationBoundsCohomology.N1.consequence_two_global
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:55:53.219192+00:00
-- url     : https://prove2.me/theorems/0962ac1a-9331-5be1-8125-e59b9863f3cc
-- title:
--   N1: consequence two global
-- statement:
--   The N1 construction uses the consequence two global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/AffineLineLocalAcyclicityOfStrictHenselianPoints.lean#L121-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/AffineLineLocalAcyclicityOfStrictHenselianPoints.lean#L121-L140

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_86.hex_5f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_MemCoboundariesOfIsOneCoboundary
import Definitions.hex_c1.hex_e2.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_GammaStableOfGammaQUnitHolds
import Definitions.hex_c5.hex_1f.Def_Formalism_CoboundaryTransfers_GammaStableTransfers_DiffOneSmulOfTower
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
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

theorem Formalism.RepresentationBoundsCohomology.N1.consequence_two_global : GlobalWachProductConsequence := by sorry
