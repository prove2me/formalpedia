-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.continuousOn_integral_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:31:52.961859+00:00
-- url     : https://prove2.me/submissions/ecf00265-d8d5-446a-b392-4ddde9ad92ee

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution {P X : Type} [TopologicalSpace P] [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (N : Measure X) [IsFiniteMeasureOnCompacts N]
    {C : Set P} (hC : IsCompact C) (Ψ Ψ' : P → X → X)
    (hΨ : ContinuousOn (Function.uncurry Ψ) (C ×ˢ Set.univ))
    (hΨ' : ContinuousOn (Function.uncurry Ψ') (C ×ˢ Set.univ))
    (hinv : ∀ p ∈ C, ∀ x, Ψ' p (Ψ p x) = x) (φ : X → ℝ) (hφ : Continuous φ)
    (hs : HasCompactSupport φ) :
    ContinuousOn (fun p => ∫ x, φ (Ψ p x) ∂N) C ∧ ∀ p ∈ C, Integrable (fun x => φ (Ψ p x)) N := by
  have hk : IsCompact (Function.uncurry Ψ' '' (C ×ˢ tsupport φ)) :=
    (hC.prod hs).image_of_continuousOn (hΨ'.mono (Set.prod_mono le_rfl (Set.subset_univ _)))
  have hz : ∀ p x, p ∈ C → x ∉ Function.uncurry Ψ' '' (C ×ˢ tsupport φ) → φ (Ψ p x) = 0 := by
    intro p x hp hx
    by_contra h
    exact hx ⟨(p, Ψ p x), ⟨hp, subset_tsupport _ h⟩, hinv p hp x⟩
  refine ⟨continuousOn_integral_of_compact_support (f := fun p x => φ (Ψ p x)) hk
    (hφ.comp_continuousOn hΨ) hz, fun p hp => ?_⟩
  have hc : Continuous fun x => φ (Ψ p x) := by
    refine hφ.comp ?_
    have := hΨ.comp_continuous (f := fun x => (p, x)) (by fun_prop) (fun x => ⟨hp, trivial⟩)
    exact this
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hk fun x hx => hz p x hp hx)
end GlobalTheory.GaugeEx.GramDensity
