-- Prove2me | Theorems.hex_24.hex_82.Thm_GlobalTheory_RayMaximal_unramIn_of_isModulus
-- name    : GlobalTheory.RayMaximal.unramIn_of_isModulus
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:10:31.803706+00:00
-- url     : https://prove2.me/theorems/2482a81c-9e17-5367-9025-cb35c5391eb7
-- title:
--   Ray Maximal: unram In of is Modulus
-- statement:
--   The Ray Maximal construction uses the unram In of is Modulus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/NonemptyAlgHomOfIsRayOfDvd.lean#L53-L57

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_89.hex_db.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ForallHeckeIdealIff
import Definitions.hex_25.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotInjectiveTwoPrimesEqualNormCofinite
import Definitions.hex_ac.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwoPrimesSameNormOfTrivialFrobenius
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureFrobeniusElementsEqTop
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.NT GlobalTheory.FieldSize
open GlobalTheory GlobalTheory.RayMaximal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.RayMaximal.unramIn_of_isModulus {L : Type} [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    {𝔪 : Ideal (𝓞 K)} (h : ∀ χ : (L ≃ₐ[K] L) →* ℂˣ, IsModulus L χ 𝔪) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hp : ¬ 𝔭.asIdeal ∣ 𝔪) : UnramIn L 𝔭 := by sorry
