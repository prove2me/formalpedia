-- Prove2me | Theorems.hex_21.hex_1b.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_resolvent_kills_class
-- name    : Formalism.RepresentationBoundsCohomology.N2.lagrange_resolvent_kills_class
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:29:49.926785+00:00
-- url     : https://prove2.me/theorems/211b97fc-85f9-43b8-a951-7601ddca0bc5
-- title:
--   N2: lagrange resolvent kills class
-- statement:
--   The N2 construction uses the lagrange resolvent kills class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L105-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/MemSpanOfFrobeniusMemSpan.lean#L105-L113

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial

theorem Formalism.RepresentationBoundsCohomology.N2.lagrange_resolvent_kills_class : StatLagrangeKill := by sorry
