-- Prove2me | Theorems.hex_2b.hex_a6.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_freeKTop
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeKTop
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:52.77161+00:00
-- url     : https://prove2.me/theorems/2ba6c2df-1da4-5a73-b5b0-6f22aaac600d
-- title:
--   Torsion Bound Cyclotomic: free KTop
-- statement:
--   The Torsion Bound Cyclotomic construction uses the free KTop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L210-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/CancelRight.lean#L210-L219

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeKTop : StatFreeKTop := by sorry
