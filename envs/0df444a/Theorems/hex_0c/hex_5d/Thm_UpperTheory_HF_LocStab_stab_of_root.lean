-- Prove2me | Theorems.hex_0c.hex_5d.Thm_UpperTheory_HF_LocStab_stab_of_root
-- name    : UpperTheory.HF.LocStab.stab_of_root
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:33:04.693898+00:00
-- url     : https://prove2.me/theorems/0c5de4b5-3c7b-4fb9-b1a9-a24a5edda041
-- title:
--   Loc Stab: stab of root
-- statement:
--   The Loc Stab construction uses the stab of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L191-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L191-L209

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.HF.LocStab.stab_of_root (c : E →+* PadicAlgCl l) {α : E}
    (hα : IntermediateField.adjoin ℚ {α} = ⊤) (s : E ≃ₐ[ℚ] E)
    (v : HeightOneSpectrum (𝓞 E)) (hc : ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1)
    (hroot : aeval (c (s α)) (minpoly ℚ_[l] (c α)) = 0) :
    s • v.asIdeal = v.asIdeal := by sorry
