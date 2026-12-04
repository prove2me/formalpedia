-- Prove2me | Theorems.hex_34.hex_2d.Thm_GroundTheory_Automorphic_GJMatrix_poissonPi_tensor_cosetIndicator
-- name    : GroundTheory.Automorphic.GJMatrix.poissonPi_tensor_cosetIndicator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:47:11.675125+00:00
-- url     : https://prove2.me/theorems/342d6d8b-ed3f-4d25-aac6-057f210f48c8
-- title:
--   GJMatrix: poisson Pi tensor coset Indicator
-- statement:
--   The GJMatrix construction uses the poisson Pi tensor coset Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L279-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixAdelic.lean#L279-L300

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.poissonPi_tensor_cosetIndicator (φ : 𝓢(ι → mixedSpace K, ℂ))
    (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (b : ι → 𝔸ᶠ[K]) :
    Summable (fun ξ : ι → K ↦ ‖schwartzBruhatTensorPi φ
        (finiteTensor fun i ↦ cosetIndicator J (b i)) (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      Summable (fun ξ : ι → K ↦ ‖adelicFourierPi K (schwartzBruhatTensorPi φ
        (finiteTensor fun i ↦ cosetIndicator J (b i))) (fun i ↦ algebraMap K 𝔸[K] (ξ i))‖) ∧
      ∑' ξ : ι → K, schwartzBruhatTensorPi φ (finiteTensor fun i ↦ cosetIndicator J (b i))
          (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
        ∑' ξ : ι → K, adelicFourierPi K (schwartzBruhatTensorPi φ
          (finiteTensor fun i ↦ cosetIndicator J (b i))) (fun i ↦ algebraMap K 𝔸[K] (ξ i)) := by sorry
