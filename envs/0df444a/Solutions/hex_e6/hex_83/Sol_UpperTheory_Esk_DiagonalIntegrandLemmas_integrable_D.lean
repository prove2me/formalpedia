-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalIntegrandLemmas.integrable_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:37:52.226327+00:00
-- url     : https://prove2.me/submissions/217779e5-c8f8-4359-9542-1cc4e8fde2a2

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
import Theorems.hex_9c.hex_86.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_D_ne
import Theorems.hex_e9.hex_3f.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_cont_D
import Theorems.hex_e9.hex_24.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_bound
import Theorems.hex_1c.hex_31.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_integrable_of_bound
import Theorems.hex_e6.hex_ca.Thm_UpperTheory_Esk_DiagonalIntegrandLemmas_le_one_add_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
theorem _root_.solution {A s : ℝ} (hA : A ≠ 0) (hs : 1 ≤ s) {k : ℕ} (hk : 4 ≤ k) :
    Integrable fun x => (D A s x ^ k)⁻¹ := by
  obtain ⟨K, hK, h⟩ := bound hA hs hk
  refine integrable_of_bound (((cont_D A s).pow k).inv₀ fun x => pow_ne_zero _ (D_ne (by linarith) x)) hK
    fun x => (h x).trans (le_one_add_sq x K hK)
end UpperTheory.Esk.DiagonalIntegrandLemmas
