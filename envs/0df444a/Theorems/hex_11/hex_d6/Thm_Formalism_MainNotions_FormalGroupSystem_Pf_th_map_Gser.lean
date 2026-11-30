-- Prove2me | Theorems.hex_11.hex_d6.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_map_Gser
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_map_Gser
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:29:14.718073+00:00
-- url     : https://prove2.me/theorems/11d6847f-4dc5-533c-9859-c54d37d6850f
-- title:
--   Pf: th map Gser
-- statement:
--   The Pf construction uses the th map Gser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExistsAtPiG1EqCPowMulIntegralSeries.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExistsAtPiG1EqCPowMulIntegralSeries.lean#L101-L114

import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_map_Gser {p : ℕ} {K K2 : Type} [Field K] [Field K2] (φ : K →+* K2) (c c' : K) :
    MvPowerSeries.map φ (Gser p c c') = Gser p (φ c) (φ c') := by sorry
