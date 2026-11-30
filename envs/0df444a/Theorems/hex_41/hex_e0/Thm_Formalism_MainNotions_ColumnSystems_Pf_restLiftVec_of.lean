-- Prove2me | Theorems.hex_41.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_restLiftVec_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restLiftVec_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:13:56.567506+00:00
-- url     : https://prove2.me/theorems/41e0323a-6cb6-56fd-ae1c-749029b105a6
-- title:
--   Pf: rest Lift Vec of
-- statement:
--   The Pf construction uses the rest Lift Vec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L158-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairLift.lean#L158-L164

import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_e0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.restLiftVec_of (h : RestPairLift) : RestLiftVec := by sorry
