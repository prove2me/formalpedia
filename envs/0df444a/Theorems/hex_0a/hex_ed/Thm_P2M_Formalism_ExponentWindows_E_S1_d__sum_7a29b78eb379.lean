-- Prove2me | Theorems.hex_0a.hex_ed.Thm_P2M_Formalism_ExponentWindows_E_S1_d__sum_7a29b78eb379
-- name    : P2M_Formalism_ExponentWindows_E_S1_d__sum_7a29b78eb379
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:51:37.568747+00:00
-- url     : https://prove2.me/theorems/0aed3c6e-b70c-4e4c-a54c-b59b4505a521
-- title:
--   P2 M Formalism Exponent Windows E S1 d  sum 7a29b78eb379: P2 M Formalism Exponent Windows E S1 d  sum 7a29b78eb379
-- statement:
--   The P2 M Formalism Exponent Windows E S1 d  sum 7a29b78eb379 construction uses the P2 M Formalism Exponent Windows E S1 d  sum 7a29b78eb379 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L366-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L366-L369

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
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem P2M_Formalism_ExponentWindows_E_S1_d__sum_7a29b78eb379 {ι : Type} (s : Finset ι) (f : ι → ZMod n → V) :
    L.dγ (∑ c ∈ s, f c) = ∑ c ∈ s, L.dγ (f c) := by sorry

alias «Formalism».«ExponentWindows».«E».«S1».«dγ_sum» := P2M_Formalism_ExponentWindows_E_S1_d__sum_7a29b78eb379
