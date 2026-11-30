-- Prove2me | Theorems.hex_3b.hex_00.Thm_Formalism_IndefR_Fock_Alg_onb_data
-- name    : Formalism.IndefR.Fock.Alg.onb_data
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:52.217622+00:00
-- url     : https://prove2.me/theorems/3b0006f6-a829-576a-b20e-3ced715f5d15
-- title:
--   Alg: onb data
-- statement:
--   The Alg construction uses the onb data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L376-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/TraceSingleMulSingle.lean#L376-L407

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk

theorem Formalism.IndefR.Fock.Alg.onb_data {k p : ℕ} {G s B : Matrix (Fin k) (Fin k) ℂ} (h : IsONBasis G s B p) :
    ∃ ε : Fin k → ℝ, (∀ a, (ε a = 1 ∧ a.val < p) ∨ (ε a = -1 ∧ p ≤ a.val)) ∧ B⁻¹ * B = 1 ∧ B * B⁻¹ = 1 ∧
      s = B * diagonal (fun a => (ε a : ℂ)) * B⁻¹ ∧ G = B⁻¹ᴴ * diagonal (fun a => (ε a : ℂ)) * B⁻¹ ∧
      G⁻¹ = B * diagonal (fun a => (ε a : ℂ)) * Bᴴ ∧
      s * s = 1 ∧ sᴴ * G * s = G ∧ sᴴ * G = G * s ∧ G⁻¹ * sᴴ = s * G⁻¹ := by sorry
