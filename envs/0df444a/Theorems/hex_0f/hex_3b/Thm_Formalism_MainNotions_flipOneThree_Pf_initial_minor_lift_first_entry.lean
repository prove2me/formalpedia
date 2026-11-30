-- Prove2me | Theorems.hex_0f.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_initial_minor_lift_first_entry
-- name    : Formalism.MainNotions.flipOneThree.Pf.initial_minor_lift_first_entry
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:58:47.308538+00:00
-- url     : https://prove2.me/theorems/0f3be49d-f43d-530f-a803-85da6d9c98ba
-- title:
--   Pf: initial minor lift first entry
-- statement:
--   The Pf construction uses the initial minor lift first entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/InitialMinorLiftFirstEntry.lean#L144-L149

import Definitions.hex_02.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_DerivativeRepresentation
import Definitions.hex_08.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_InitialMinorLiftFirstEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.initial_minor_lift_first_entry (A : Type) [CommRing A] (r s : ℕ) (hs' : s + 1 ≤ r + 1 + 1) (I : Fin s → Fin r) :
    RowA 0 (initMinor A (qcLiftI I) hs') 1 := by sorry
