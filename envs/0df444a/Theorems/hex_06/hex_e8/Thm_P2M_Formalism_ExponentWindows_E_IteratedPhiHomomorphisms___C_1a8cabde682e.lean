-- Prove2me | Theorems.hex_06.hex_e8.Thm_P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
-- name    : P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:40:08.504351+00:00
-- url     : https://prove2.me/theorems/06e864b4-bd82-4a29-9d1e-5dad8dc8f8bf
-- title:
--   P2 M Formalism Exponent Windows E Iterated Phi Homomorphisms   C 1a8cabde682e: P2 M Formalism Exponent Windows E Iterated Phi Homomorphisms   C 1a8cabde682e
-- statement:
--   The P2 M Formalism Exponent Windows E Iterated Phi Homomorphisms   C 1a8cabde682e construction uses the P2 M Formalism Exponent Windows E Iterated Phi Homomorphisms   C 1a8cabde682e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean#L98-L101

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

theorem P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e (L : Lat B n V) (i : ZMod n) (a : O) (v : V) : L.γ i (C a • v) = C a • L.γ i v := by sorry

alias «Formalism».«ExponentWindows».«E».«IteratedPhiHomomorphisms».«γ_C» := P2M_Formalism_ExponentWindows_E_IteratedPhiHomomorphisms___C_1a8cabde682e
