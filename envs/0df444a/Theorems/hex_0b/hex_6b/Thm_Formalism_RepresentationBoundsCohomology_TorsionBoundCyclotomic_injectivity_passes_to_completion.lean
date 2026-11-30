-- Prove2me | Theorems.hex_0b.hex_6b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_injectivity_passes_to_completion
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.injectivity_passes_to_completion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:15:04.264026+00:00
-- url     : https://prove2.me/theorems/0b6b447e-c668-4e57-a284-ce37e83ad66c
-- title:
--   Torsion Bound Cyclotomic: injectivity passes to completion
-- statement:
--   The Torsion Bound Cyclotomic construction uses the injectivity passes to completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InjectivityPassesToCompletion.lean#L7-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InjectivityPassesToCompletion.lean#L7-L74

import Definitions.hex_ea.hex_af.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Complete
import Definitions.hex_b7.hex_4a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InjectivityPassesToCompletion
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

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.injectivity_passes_to_completion : InjectivityPassesToCompletion := by sorry
