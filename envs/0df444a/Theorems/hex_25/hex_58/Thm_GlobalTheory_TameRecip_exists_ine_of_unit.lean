-- Prove2me | Theorems.hex_25.hex_58.Thm_GlobalTheory_TameRecip_exists_ine_of_unit
-- name    : GlobalTheory.TameRecip.exists_ine_of_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:45:33.127743+00:00
-- url     : https://prove2.me/theorems/25581184-6577-408c-8b3f-d660d67c9e15
-- title:
--   Tame Recip: exists ine of unit
-- statement:
--   The Tame Recip construction uses the exists ine of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIneOfUnit.lean#L13-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIneOfUnit.lean#L13-L111

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_23.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobFixOfEisensteinStatement
import Definitions.hex_b6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusInvMulMemInertiaStatement
import Definitions.hex_82.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusRatioPiCongrTameUnitStatement
import Definitions.hex_e8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitPowNormVSubOneStatement
import Definitions.hex_9e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaPowResidueCardSubOneApplyOfPowMemStatement
import Definitions.hex_10.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIneOfUnit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal

theorem GlobalTheory.TameRecip.exists_ine_of_unit : GlobalTheory.Published.GlobalArtinReciprocity → ∀ (E Ω : Type) [Field E] [NumberField E] [IsTotallyComplex E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (art : Ideles E →* Gab E Ω), IsGlobalArtin art → ∀ (v : HeightOneSpectrum (𝓞 E)) (A : ValuationSubring Ω), Formalism.ConjugateSelfDual.IsPlaceOver A v → ∀ ϖ : 𝓞 E, ϖ ∈ v.asIdeal → ϖ ∉ v.asIdeal ^ 2 → ∀ π : Ω, π ^ (normV v - 1) = algebraMap E Ω (ϖ : E) → ∀ (x : (v.adicCompletion E)ˣ) (u : 𝓞 E), IsUnitAt v x → Valued.v ((x : v.adicCompletion E) - algebraMap E (v.adicCompletion E) (u : E)) < 1 → ∃ σ ∈ Ine (F := E) A, toAb E Ω σ = art (localIdele E v x) ∧ A.valuation (σ π / π - algebraMap E Ω (u : E)) < 1 := by sorry
