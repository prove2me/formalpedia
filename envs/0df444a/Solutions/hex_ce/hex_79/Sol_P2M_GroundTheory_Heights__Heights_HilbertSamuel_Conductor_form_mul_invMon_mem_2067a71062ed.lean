-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_form_mul_invMon_mem_2067a71062ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:31:36.08921+00:00
-- url     : https://prove2.me/submissions/0d99264b-6fe2-4691-8f78-7b7f39fb2cdd

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PFiniteIntegralClosure
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Theorems.hex_d9.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_prod_zpow_eq_invMon_352c19b8d90e
import Theorems.hex_fd.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_aeval_mul_prod_zpow_09b14d6e79a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {δ : K → ℕ} {g : MRing ι}
    (hg : IsMultiHomog g δ) : aeval y g * invMon y c δ ∈ chartRingZ y c := by
  rw [← prod_zpow_eq_invMon, NmSectionsRationalProof.aeval_mul_prod_zpow y c hg, chartRingZ,
    Algebra.adjoin_range_eq_range_aeval]
  exact ⟨g, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
