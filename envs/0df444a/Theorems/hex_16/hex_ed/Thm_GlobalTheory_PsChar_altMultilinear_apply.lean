-- Prove2me | Theorems.hex_16.hex_ed.Thm_GlobalTheory_PsChar_altMultilinear_apply
-- name    : GlobalTheory.PsChar.altMultilinear_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:10.108163+00:00
-- url     : https://prove2.me/theorems/16edc7e6-739a-4f8f-85bc-8735bde84309
-- title:
--   Ps Char: alt Multilinear apply
-- statement:
--   The Ps Char construction uses the alt Multilinear apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearExtension.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLinearExtension.lean#L50-L51

import Mathlib
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_99.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLinearExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar
variable {R A : Type*} [CommRing A] [Ring R] [Algebra A R]

theorem GlobalTheory.PsChar.altMultilinear_apply (T : R →ₗ[A] A) (n : ℕ) (x : Fin n → R) :
    altMultilinear T n x = alt (fun r => T r) n x := by sorry
