-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.tsum_algebraMap_eq_tsum_adelicFourierPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:08:18.676251+00:00
-- url     : https://prove2.me/submissions/ee9ca24f-fa79-484e-95a6-cb1cc9961969

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_ae.hex_44.Thm_GroundTheory_Automorphic_GJMatrix_poisson_of_mem_schwartzBruhatPi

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
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {F : (ι → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K ι) :
    ∑' ξ : ι → K, F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      ∑' ξ : ι → K, adelicFourierPi K F (fun i ↦ algebraMap K 𝔸[K] (ξ i)) :=
  (poisson_of_mem_schwartzBruhatPi hF).2.2
end GroundTheory.Automorphic.GJMatrix
