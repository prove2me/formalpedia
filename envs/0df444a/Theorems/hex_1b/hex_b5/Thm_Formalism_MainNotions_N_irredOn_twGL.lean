-- Prove2me | Theorems.hex_1b.hex_b5.Thm_Formalism_MainNotions_N_irredOn_twGL
-- name    : Formalism.MainNotions.N.irredOn_twGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:56:48.975722+00:00
-- url     : https://prove2.me/theorems/1bb5632c-980f-4418-8ebb-bff140075613
-- title:
--   N: irred On tw GL
-- statement:
--   The N construction uses the irred On tw GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/ResidualIrreducibleOfTheorem.lean#L30-L47

import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.irredOn_twGL {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
    (f : A →+* Formalism.CyclotomicNorms.Fbar ℓ) (ρ : Γ →* GL (Fin n) A) (ξ : Γ →* Aˣ)
    (h : Formalism.CyclotomicNorms.IrredOn (mapRep f ρ) ⊤) : Formalism.CyclotomicNorms.IrredOn (mapRep f (Formalism.MainNotions.SumRepresentations.At.twGL ρ ξ)) ⊤ := by sorry
