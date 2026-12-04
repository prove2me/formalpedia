-- Prove2me | Theorems.hex_37.hex_a5.Thm_UpperTheory_finrank_pointDerivations_vanishing_eq_of_isCompl
-- name    : UpperTheory.finrank_pointDerivations_vanishing_eq_of_isCompl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:29:11.536241+00:00
-- url     : https://prove2.me/theorems/37a517a4-79b8-5c48-8b68-ff65a86ababb
-- title:
--   Upper Theory: finrank point Derivations vanishing eq of is Compl
-- statement:
--   The Upper Theory construction uses the finrank point Derivations vanishing eq of is Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FinrankPointDerivationsVanishingEqOfIsCompl.lean#L74-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/FinrankPointDerivationsVanishingEqOfIsCompl.lean#L74-L150

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_4e.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FinrankPointDerivationsVanishingEqOfIsCompl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial

theorem UpperTheory.finrank_pointDerivations_vanishing_eq_of_isCompl :
    ∀ {O R E : Type} [CommRing O] [IsDomain O] [CommRing R] [Algebra O R] [Field E] [Algebra O E] [IsFractionRing O E] (n : ℕ) (P : Ideal R) (x : R →ₐ[O] O) (φ : R →ₐ[O] MvPowerSeries (Fin n) E), UpperTheory.V.Loc.IsCompl P x φ → ∀ T : Submodule E (R →ₗ[O] E), (∀ δ, δ ∈ T ↔ (∀ a b, δ (a * b) = algebraMap O E (x a) * δ b + algebraMap O E (x b) * δ a) ∧ ∀ a ∈ P, δ a = 0) → Module.finrank E ↥T = n := by sorry
