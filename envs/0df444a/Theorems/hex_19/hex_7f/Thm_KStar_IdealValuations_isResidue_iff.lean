-- Prove2me | Theorems.hex_19.hex_7f.Thm_KStar_IdealValuations_isResidue_iff
-- name    : KStar.IdealValuations.isResidue_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:33:00.59713+00:00
-- url     : https://prove2.me/theorems/197f5bd4-ba06-56ca-8ad8-98f42adc23e7
-- title:
--   Ideal Valuations: is Residue iff
-- statement:
--   The Ideal Valuations construction uses the is Residue iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/Residue.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IdealValuations/Residue.lean#L15-L37

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]

theorem KStar.IdealValuations.isResidue_iff (P : Ideal (𝓞 K)) [P.IsMaximal] (x : K) (r : 𝓞 K ⧸ P) :
    IsResidue P x r ↔ ∃ y : locAt P, (y : K) = x ∧ residueHom P y = r := by sorry
