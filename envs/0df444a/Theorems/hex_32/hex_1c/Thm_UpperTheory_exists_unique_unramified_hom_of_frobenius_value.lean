-- Prove2me | Theorems.hex_32.hex_1c.Thm_UpperTheory_exists_unique_unramified_hom_of_frobenius_value
-- name    : UpperTheory.exists_unique_unramified_hom_of_frobenius_value
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:51.715235+00:00
-- url     : https://prove2.me/theorems/321c4769-9c4f-5ad2-9f59-f89bebe4a3bb
-- title:
--   Upper Theory: exists unique unramified hom of frobenius value
-- statement:
--   The Upper Theory construction uses the exists unique unramified hom of frobenius value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsUniqueUnramifiedHomOfFrobeniusValue.lean#L8-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsUniqueUnramifiedHomOfFrobeniusValue.lean#L8-L104

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_d9.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUniqueUnramifiedCocycleFrobeniusValue
import Definitions.hex_82.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IotaFacts
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_ca.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsUniqueUnramifiedHomOfFrobeniusValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing

theorem UpperTheory.exists_unique_unramified_hom_of_frobenius_value :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (v : ℕ), v.Prime → ∀ (A : ValuationSubring Ω), A.valuation (v : Ω) < 1 → ∀ σ : ↥(Dec (F := ℚ) A), Formalism.ConjugateSelfDual.IsFrob (F := ℚ) A v (σ : G ℚ Ω) → ∀ (E : Type) [AddCommGroup E] [Module ℚ_[l] E] [Module.Finite ℚ_[l] E], (∀ e : E, ∃ u : ↥(Dec (F := ℚ) A) → E, QCont l u ∧ (∀ g h, u (g * h) = u g + u h) ∧ (∀ g : ↥(Dec (F := ℚ) A), (g : G ℚ Ω) ∈ Ine (F := ℚ) A → u g = 0) ∧ u σ = e) ∧ ∀ u : ↥(Dec (F := ℚ) A) → E, QCont l u → (∀ g h, u (g * h) = u g + u h) → (∀ g : ↥(Dec (F := ℚ) A), (g : G ℚ Ω) ∈ Ine (F := ℚ) A → u g = 0) → u σ = 0 → u = 0 := by sorry
