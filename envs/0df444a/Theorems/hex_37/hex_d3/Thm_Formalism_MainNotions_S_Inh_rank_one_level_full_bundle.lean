-- Prove2me | Theorems.hex_37.hex_d3.Thm_Formalism_MainNotions_S_Inh_rank_one_level_full_bundle
-- name    : Formalism.MainNotions.S.Inh.rank_one_level_full_bundle
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:45.808763+00:00
-- url     : https://prove2.me/theorems/37d33bd5-8ebe-50ad-b254-96ae6eb83e82
-- title:
--   Inh: rank one level full bundle
-- statement:
--   The Inh construction uses the rank one level full bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1314-L1319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L1314-L1319

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.S.Inh.rank_one_level_full_bundle (r : ℕ) (C : ℝ) (N : ℕ) :
    ∃ (L : Lev) (u u' : Fin (L.k0 + 1) → ℝ) (I : Set ℝ) (h : L.Haar) (A : ℝ) (mm : ℕ),
      L.r = r ∧ HypC L u u' I ∧ h.Ok ∧ Big C L N A mm := by sorry
