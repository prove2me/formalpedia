-- Prove2me | Theorems.hex_0e.hex_a4.Thm_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms_hom_phiIt
-- name    : Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.hom_phiIt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:30:17.405859+00:00
-- url     : https://prove2.me/theorems/0ea463c6-d302-402d-9b81-77e53a426440
-- title:
--   Iterated Phi Homomorphisms: hom phi It
-- statement:
--   The Iterated Phi Homomorphisms construction uses the hom phi It property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L122-L126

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']

theorem Formalism.ExponentWindows.E.IteratedPhiHomomorphisms.hom_phiIt {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L') (i : ZMod n) (k : ℕ) (v : V) :
    h.f (L.phiIt i k v) = L'.phiIt i k (h.f v) := by sorry
