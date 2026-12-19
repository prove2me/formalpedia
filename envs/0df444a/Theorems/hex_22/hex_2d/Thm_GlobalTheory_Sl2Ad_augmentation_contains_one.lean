-- Prove2me | Theorems.hex_22.hex_2d.Thm_GlobalTheory_Sl2Ad_augmentation_contains_one
-- name    : GlobalTheory.Sl2Ad.augmentation_contains_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:26:12.323035+00:00
-- url     : https://prove2.me/theorems/222d0bad-9c23-5b28-9140-2314f54873ed
-- title:
--   Sl2 Ad: augmentation contains one
-- statement:
--   The Sl2 Ad construction uses the augmentation contains one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAugmentationCombinationEqIdTracelessIrredu.lean#L52-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAugmentationCombinationEqIdTracelessIrredu.lean#L52-L109

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNatCoeffsDetSumSmulNeZeroStatement
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemOfMulClosedOfDetNeZeroStatement
import Definitions.hex_3e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2AdjointNoInvariantOfIrreducibleStatement
import Definitions.hex_f4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceFormNeZeroOfStableLineIrreducibleStatement
import Definitions.hex_f7.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AugSpanOneMemOfOrthogonalThreeStatement
import Definitions.hex_7c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAugmentationCombinationEqIdTracelessIrredu
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory.Sl2Ad

theorem GlobalTheory.Sl2Ad.augmentation_contains_one : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin 2) (Qbar l)), (∀ g i j, (r g : Matrix (Fin 2) (Fin 2) (Qbar l)) i j ∈ c.O) → IsIrr r → ∃ (n : ℕ) (γ : Fin n → Γ) (a : Fin n → ℚ_[l]), ∀ X : Matrix (Fin 2) (Fin 2) (Qbar l), X.trace = 0 → X = ∑ i, a i • ((r (γ i) : Matrix (Fin 2) (Fin 2) (Qbar l)) * X * ((r (γ i))⁻¹ : GL (Fin 2) (Qbar l)) - X) := by sorry
