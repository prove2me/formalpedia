-- Prove2me | Theorems.hex_18.hex_61.Thm_Formalism_MainNotions_S_Inh_block_rep_is_hc_type_W
-- name    : Formalism.MainNotions.S.Inh.block_rep_is_hc_type_W
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:44:30.243239+00:00
-- url     : https://prove2.me/theorems/1861f7f0-e7ac-57cb-8787-e91e1059d64d
-- title:
--   Inh: block rep is hc type W
-- statement:
--   The Inh construction uses the block rep is hc type W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L293-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TopsChoicePartA.lean#L293-L301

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
variable (k0 r : ℕ) (Hp Hq : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℂ Hp] [FiniteDimensional ℂ Hp]
    [NormedAddCommGroup Hq] [InnerProductSpace ℂ Hq] [FiniteDimensional ℂ Hq]
    (σ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hp →L[ℂ] Hp))
    (σ' : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (Hq →L[ℂ] Hq))

theorem Formalism.MainNotions.S.Inh.block_rep_is_hc_type_W {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : Fin (k0 + 1) → ℝ)
    (τ : Matrix (Fin (k0 + 1)) (Fin (k0 + 1)) ℂ → (H →L[ℂ] H)) (hτ : Formalism.MainNotions.S.IsHCTypeU (k0 + 1) u τ) :
    Formalism.MainNotions.S.IsHCTypeW (k0 + 1) r (negativeBasisVector k0 r) u (fun g => τ (upperBlockOfMatrix k0 r g)) := by sorry
