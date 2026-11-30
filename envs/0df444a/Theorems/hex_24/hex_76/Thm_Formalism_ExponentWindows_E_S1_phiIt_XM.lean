-- Prove2me | Theorems.hex_24.hex_76.Thm_Formalism_ExponentWindows_E_S1_phiIt_XM
-- name    : Formalism.ExponentWindows.E.S1.phiIt_XM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:39:24.867795+00:00
-- url     : https://prove2.me/theorems/24765717-0a37-4dc2-8b6c-b6d28980f4d7
-- title:
--   S1: phi It XM
-- statement:
--   The S1 construction uses the phi It XM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L152-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L152-L158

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)

theorem Formalism.ExponentWindows.E.S1.phiIt_XM (c : ZMod n) (j M : ℕ) {f : PowerSeries O}
    (hf : ((⇑B.φ)^[j] X) ^ M ∈ Ideal.span {f}) {v : V} (hv : v ∈ sm (X ^ M) (L.N c)) :
    L.phiIt c j v ∈ sm f (L.pull c j) := by sorry
