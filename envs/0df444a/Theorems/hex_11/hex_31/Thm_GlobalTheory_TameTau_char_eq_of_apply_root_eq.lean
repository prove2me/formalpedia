-- Prove2me | Theorems.hex_11.hex_31.Thm_GlobalTheory_TameTau_char_eq_of_apply_root_eq
-- name    : GlobalTheory.TameTau.char_eq_of_apply_root_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:18.176345+00:00
-- url     : https://prove2.me/theorems/1131cbc4-f84d-53fe-ad16-1f7488699d6b
-- title:
--   Tame Tau: char eq of apply root eq
-- statement:
--   The Tame Tau construction uses the char eq of apply root eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharEqOfApplyRootEq.lean#L14-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharEqOfApplyRootEq.lean#L14-L52

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_36.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRootStatement
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTameQuotientJointPowersTameGeneratorStatement
import Definitions.hex_03.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharacterIndependentUniformizer
import Definitions.hex_ff.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootOfUnityCongrUnitAtPlaceStatement
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameRepConjugateInertia
import Definitions.hex_4b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharEqOfApplyRootEq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameTau

theorem GlobalTheory.TameTau.char_eq_of_apply_root_eq : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (P : HeightOneSpectrum (𝓞 E)), IsPlaceOver A P → ∀ {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (χ : G E Ω →* Oˣ), Continuous (fun g => ((χ g : Oˣ) : O)) → ∀ (m : ℕ), 0 < m → ((m : ℕ) : 𝓞 E) ∉ P.asIdeal → (∀ σ ∈ Ine (F := E) A, χ σ ^ m = 1) → ∀ (ϖ : 𝓞 E), ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → ∀ π : Ω, π ^ m = algebraMap E Ω (ϖ : E) → ∀ σ ∈ Ine (F := E) A, ∀ σ' ∈ Ine (F := E) A, σ π = σ' π → χ σ = χ σ' := by sorry
