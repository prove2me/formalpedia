-- Prove2me | Theorems.hex_43.hex_d3.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_InSum_mono
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.InSum.mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:30:37.212149+00:00
-- url     : https://prove2.me/theorems/43d3689d-0d4d-4b00-9f2c-79c5bd3914f5
-- title:
--   In Sum: mono
-- statement:
--   The In Sum construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L41-L44

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.InSum.mono {D : AddSubgroup V} {S S' : Submodule (PowerSeries O) V} (h : S ≤ S') {e : V}
    (he : InSum D S e) : InSum D S' e := by sorry
