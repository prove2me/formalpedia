-- Prove2me | Theorems.hex_47.hex_27.Thm_Formalism_RepresentationBoundsCohomology_FIN_theorem_n_five_real_all_second
-- name    : Formalism.RepresentationBoundsCohomology.FIN.theorem_n_five_real_all_second
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:03.97513+00:00
-- url     : https://prove2.me/theorems/472738c0-d967-53a6-9c58-d39a9fde9eea
-- title:
--   FIN: theorem n five real all second
-- statement:
--   The FIN construction uses the theorem n five real all second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TopAll.lean#L117-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/RealClassMaps/RealClassMapProofs/TopAll.lean#L117-L163

import Definitions.hex_05.hex_0c.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapEverySecondPlace
import Definitions.hex_53.hex_45.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TheoremNFiveRealLift
import Definitions.hex_f9.hex_70.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_TheoremNFiveAllForms
import Definitions.hex_4e.hex_b7.Def_Formalism_WachLatticeTwists_RealClassMaps_RealClassMapProofs_TopAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.FIN
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.T2
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG IsCycOn)
set_option maxHeartbeats 8000000

theorem Formalism.RepresentationBoundsCohomology.FIN.theorem_n_five_real_all_second : RealClassMapEverySecondPlace := by sorry
