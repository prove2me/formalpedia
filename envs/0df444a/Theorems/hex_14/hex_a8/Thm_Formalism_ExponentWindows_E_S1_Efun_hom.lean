-- Prove2me | Theorems.hex_14.hex_a8.Thm_Formalism_ExponentWindows_E_S1_Efun_hom
-- name    : Formalism.ExponentWindows.E.S1.Efun_hom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:30:06.898057+00:00
-- url     : https://prove2.me/theorems/14a86415-028f-4240-bb8d-4eea3acca3bd
-- title:
--   S1: Efun hom
-- statement:
--   The S1 construction uses the Efun hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L317-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L317-L320

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)

theorem Formalism.ExponentWindows.E.S1.Efun_hom {V' : Type} [AddCommGroup V'] [Module (PowerSeries O) V'] {L' : Lat B n V'}
    (h : LatHom L L') (i : ZMod n) :
    h.f (Efun Cu L j R i) = Efun Cu L' j (fun c => h.f (R c)) i := by sorry
