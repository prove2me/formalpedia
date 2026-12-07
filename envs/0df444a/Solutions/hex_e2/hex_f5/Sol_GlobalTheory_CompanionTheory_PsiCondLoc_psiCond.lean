-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.psiCond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:47:28.210098+00:00
-- url     : https://prove2.me/submissions/5d50f352-53f5-4150-a8d8-ded85485e3f4

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Theorems.hex_f9.hex_a5.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_exists_int_kernel
import Theorems.hex_1c.hex_d7.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_finite_bad
import Theorems.hex_0b.hex_59.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_good_of_unit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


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
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.PsiCond := by
  intro F _ _ ψ hψ
  obtain ⟨α, hα, hk⟩ := exists_int_kernel hψ
  have h1 : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      algebraMap F (Fv F v) ((α : F)⁻¹) ∈ v.adicCompletionIntegers F :=
    (algebraMap F (Af F) ((α : F)⁻¹)).2
  have h2 := (finite_bad hψ).eventually_cofinite_notMem
  filter_upwards [h1, h2] with v hv hb a
  constructor
  · intro h
    by_contra ha
    exact hb ⟨a, ha, h⟩
  · intro ha b hb'
    exact good_of_unit hk v hα hv (mul_mem ha hb')
end GlobalTheory.CompanionTheory.PsiCondLoc
