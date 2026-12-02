-- Prove2me | Theorems.hex_09.hex_63.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_congruence_annihilates_character_part
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilates_character_part
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:32.868338+00:00
-- url     : https://prove2.me/theorems/0963f3a2-2f85-5879-be1f-aaffb76e4aac
-- title:
--   Congruence Modules: congruence annihilates character part
-- statement:
--   The Congruence Modules construction uses the congruence annihilates character part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L368-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L368-L418

import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InSpanAdd
import Definitions.hex_05.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_CongruenceAnnihilatesCharacterPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TypePrimeCongruences Formalism.MainNotions.TypePrimeCongruences.CongruenceModules
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i)))
  (π : N.X i) (S : IdempotentChoiceData N i)

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.congruence_annihilates_character_part (hG : GoodCongruenceObjects N r ρ π S) (c : Fin R.t) (hc : (c : ℕ) ≠ 0)
    (φ : (S.X' → MatN N i) →ₗ[N.O i] KmodO (N.O i)) (w : KmodO (N.O i))
    (h1 : ∀ a, InR' N r S a → ∀ y, InY N r S y → φ (a * y) = S.ψχ c a • φ y)
    (h2 : ∀ γ : GE N, φ (yg N r S γ) =
      (((chiU N i ((c : ℕ) + 1) γ * (chiU N i 1 γ)⁻¹ : (N.O i)ˣ) : N.O i) - 1) • w) :
    del51 N S S.π' ^ 2 • w = 0 := by sorry
