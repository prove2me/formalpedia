-- Prove2me | Theorems.hex_03.hex_ec.Thm_Formalism_MainNotions_TypePrimeCongruences_CongruenceModules_zz_facts
-- name    : Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.zz_facts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:01:51.427698+00:00
-- url     : https://prove2.me/theorems/03ecd897-ec58-5e4d-ad58-97c3750f2220
-- title:
--   Congruence Modules: zz facts
-- statement:
--   The Congruence Modules construction uses the zz facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L278-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CongruenceAnnihilatesCharacterPart.lean#L278-L309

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

theorem Formalism.MainNotions.TypePrimeCongruences.CongruenceModules.zz_facts (hG : GoodCongruenceObjects N r ρ π S) (m : ℕ) (t : Fin m → S.X' → N.O i) (γ : Fin m → GE N)
    (ht : ∀ k, t k ∈ S.T') (hE : Eel N S = ∑ k, fun x' => t k x' • rO N i r (S.p x') (γ k)) :
    InY N r S (zz N r S m t γ) ∧
    Eel N S * zz N r S m t γ = (fun x' => del51 N S x' • (1 : MatN N i)) * zz N r S m t γ := by sorry
