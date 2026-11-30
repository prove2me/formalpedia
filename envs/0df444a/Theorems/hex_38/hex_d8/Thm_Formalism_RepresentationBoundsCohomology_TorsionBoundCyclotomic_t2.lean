-- Prove2me | Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2
-- name    : Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.t2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:35:24.707329+00:00
-- url     : https://prove2.me/theorems/38d8f7d8-84c3-4b67-8bf0-71548b7b5a1d
-- title:
--   Torsion Bound Cyclotomic: t2
-- statement:
--   The Torsion Bound Cyclotomic construction uses the t2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L10-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HodgeTateChains/HodgeTateFiltrations/InverseOperatorFromInjectivity.lean#L10-L28

import Definitions.hex_f5.hex_2a.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MinimalExponentAttained
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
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
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.t2 : InjectivityOnLayerOfPower := by sorry
