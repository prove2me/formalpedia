-- Prove2me | Theorems.hex_31.hex_50.Thm_GlobalTheory_T_hilbertSubgroup_le_ker_of_kills_inertia
-- name    : GlobalTheory.T.hilbertSubgroup_le_ker_of_kills_inertia
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:54:30.431197+00:00
-- url     : https://prove2.me/theorems/31501da1-8312-46c3-9365-180a669b9bbe
-- title:
--   T: hilbert Subgroup le ker of kills inertia
-- statement:
--   The T construction uses the hilbert Subgroup le ker of kills inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HilbertSubgroupLeKerOfKillsInertiaStatement.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HilbertSubgroupLeKerOfKillsInertiaStatement.lean#L9-L15

import Mathlib
import Definitions.hex_70.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HilbertSubgroupLeKerOfKillsInertia
import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_2b.hex_14.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HilbertClassFieldA
import Definitions.hex_d5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HilbertSubgroupLeKerOfKillsInertiaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.HilbertClassField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertSubgroup_le_ker_of_kills_inertia : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (Av : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω), (∀ v, IsPlaceOver (Av v) v) →
    ∀ (M : Type) [AddCommGroup M] (z : G E Ω → M), (∀ g h, z (g * h) = z g + z h) →
    IsLocallyConstant z → (∀ v, ∀ σ ∈ Ine (F := E) (Av v), z σ = 0) →
    (∀ c : Ω ≃ₐ[E] Ω, IsComplexConjugation c → z c = 0) →
    ∀ σ ∈ hilbertSubgroup E Ω, z σ = 0 := by sorry
