-- Prove2me | Theorems.hex_0b.hex_59.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_good_of_unit
-- name    : GlobalTheory.CompanionTheory.PsiCondLoc.good_of_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T22:26:53.921489+00:00
-- url     : https://prove2.me/theorems/0b599ed7-9bd0-542f-9b4a-acc2a69525de
-- title:
--   Psi Cond Loc: good of unit
-- statement:
--   The Psi Cond Loc construction uses the good of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L368-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterConductorCondition.lean#L368-L388

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.PsiCondLoc.good_of_unit {ψ : AddChar (AF F) ℂ} {α : 𝓞 F}
    (hk : ∀ y ∈ Formalism.UG.intAd F, ψ (pairA F 0 (algebraMap F (Af F) (α : F) * y)) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hα : α ≠ 0)
    (hv : algebraMap F (Fv F v) ((α : F)⁻¹) ∈ v.adicCompletionIntegers F) {a : Fv F v}
    (ha : a ∈ v.adicCompletionIntegers F) : psiV F ψ v a = 1 := by sorry
