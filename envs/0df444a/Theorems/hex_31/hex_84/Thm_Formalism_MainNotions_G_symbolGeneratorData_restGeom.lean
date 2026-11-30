-- Prove2me | Theorems.hex_31.hex_84.Thm_Formalism_MainNotions_G_symbolGeneratorData_restGeom
-- name    : Formalism.MainNotions.G.symbolGeneratorData.restGeom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:57:17.0757+00:00
-- url     : https://prove2.me/theorems/31840e7d-dd57-536c-aa67-d3c2c5c1e3c0
-- title:
--   symbol Generator Data: rest Geom
-- statement:
--   The symbol Generator Data construction uses the rest Geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L167-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L167-L251

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.G.symbolGeneratorData.restGeom : RestGeom := by sorry
