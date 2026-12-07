-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit.val_eq_one_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:53.601596+00:00
-- url     : https://prove2.me/submissions/ee00a48a-6c2c-49e2-af5f-619719335824

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Definitions.hex_91.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitScalingRankOneVolume
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_23.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensitiesProductConverges
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_e4.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderVolumeAlmostAll
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_74.hex_25.Thm_GlobalTheory_CompanionTheory_SW_Growth_val_alg
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_d9.hex_a3.Thm_GlobalTheory_Doubling_AlmostOne_finite
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit
theorem _root_.solution {F : Type} [Field F] [NumberField F] (a : F) (ha : a ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, Valued.v (algebraMap F (Fv F v) a) = 1 := by
  have h1 := HeightOneSpectrum.Support.finite (𝓞 F) a
  have h2 := HeightOneSpectrum.Support.finite (𝓞 F) a⁻¹
  refine Filter.eventually_cofinite.2 ((h1.union h2).subset ?_)
  intro v hv
  by_contra hc
  have hc1 : ¬ 1 < v.valuation F a := fun h => hc (Or.inl h)
  have hc2 : ¬ 1 < v.valuation F a⁻¹ := fun h => hc (Or.inr h)
  apply hv
  rw [GlobalTheory.CompanionTheory.SW.Growth.val_alg]
  have hne : v.valuation F a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [not_lt] at hc1 hc2
  rw [map_inv₀] at hc2
  exact le_antisymm hc1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 hc2)
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.ScaleNonUnit
