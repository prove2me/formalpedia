-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.integral_plane_measure_sum_products
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:39:27.748633+00:00
-- url     : https://prove2.me/submissions/cc115a52-4594-404e-a680-f9b5a27fb136

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
import Theorems.hex_6c.hex_c6.Thm_GlobalTheory_CompanionTheory_RSPlane_integral_plane_measure_product
import Theorems.hex_4f.hex_5d.Thm_GlobalTheory_CompanionTheory_RSPlane_integrable_plane_measure_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution (ψ : AddChar F Circle) {n : ℕ} {A B : Fin n → F → ℂ}
    (hA : ∀ i, Integrable (A i) (selfDualMeasure ψ)) (hB : ∀ i, Integrable (B i) (selfDualMeasure ψ)) :
    ∫ r, ∑ i, A i (r 0) * B i (r 1) ∂m2 ψ =
      ∑ i, (∫ t, A i t ∂selfDualMeasure ψ) * ∫ t, B i t ∂selfDualMeasure ψ := by
  rw [integral_finset_sum _ fun i _ => integrable_plane_measure_product ψ (hA i) (hB i)]
  exact Finset.sum_congr rfl fun i _ => integral_plane_measure_product ψ _ _
end GlobalTheory.CompanionTheory.RSPlane
