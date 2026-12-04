-- Prove2me | Theorems.hex_14.hex_a9.Thm_Formalism_MainNotions_OnePlaceExpansion_frame_bound_of_bessel_torus
-- name    : Formalism.MainNotions.OnePlaceExpansion.frame_bound_of_bessel_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T17:47:48.251534+00:00
-- url     : https://prove2.me/theorems/14a91bc5-f200-57bf-ae7b-25fd6e4cff13
-- title:
--   One Place Expansion: frame bound of bessel torus
-- statement:
--   The One Place Expansion construction uses the frame bound of bessel torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OnePlaceExpansion.lean#L71-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OnePlaceExpansion.lean#L71-L115

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Definitions.hex_f0.hex_62.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrameBlockSums
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.OnePlaceExpansion
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.FrameBoundFromBesselTorus Formalism.MainNotions.OnePlaceEstimates

theorem Formalism.MainNotions.OnePlaceExpansion.frame_bound_of_bessel_torus (D : D7) (Cgf Cf : ℝ) (hCf : 2 ≤ Cf) (hOB : OneBesselTor D Cgf) :
    Formalism.MainNotions.OnePlaceEstimates.FrameBesselBound D Cgf Cf := by sorry
