-- Prove2me | Theorems.hex_40.hex_9a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_shiftEquiv_symm_X
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_symm_X
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:43:25.182833+00:00
-- url     : https://prove2.me/theorems/409a34dd-70a2-4e96-ab1d-a3c547022ceb
-- title:
--   PB: shift Equiv symm X
-- statement:
--   The PB construction uses the shift Equiv symm X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L295-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ConstantCoeffSubstAlgHom.lean#L295-L301

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_symm_X : (shiftEquiv t ht).symm X = X - C t := by sorry
