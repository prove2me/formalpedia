-- Prove2me | Theorems.hex_3c.hex_00.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_inv_of_congr
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.inv_of_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:30:32.636018+00:00
-- url     : https://prove2.me/theorems/3c00c71f-c5a8-419e-9e85-4eabc9d294c9
-- title:
--   Iterated Phi Homomorphisms: inv of congr
-- statement:
--   The Iterated Phi Homomorphisms construction uses the inv of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L79-L85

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

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.inv_of_congr (γ : V →+ V) (U : Submodule (PowerSeries O) V) (hU : ∀ u ∈ U, γ u ∈ U)
    (a : PowerSeries O) (ha : ∀ v, γ (a • v) = a • γ v) {v w : V} (hw : γ w - w ∈ U)
    (hv : v - a • w ∈ U) : γ v - v ∈ U := by sorry
