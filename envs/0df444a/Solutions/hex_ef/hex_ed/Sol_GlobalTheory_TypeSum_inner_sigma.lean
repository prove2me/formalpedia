-- Prove2me | solution 1 for GlobalTheory.TypeSum.inner_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:28.535957+00:00
-- url     : https://prove2.me/submissions/05262990-86e9-4c62-a102-03adb519f36c

import Mathlib
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_c1.hex_94.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexificationHolds
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_TypeSum_mul_inv_UJ
import Theorems.hex_5d.hex_c2.Thm_GlobalTheory_TypeSum_inv_mem_UJ
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
import Theorems.hex_69.hex_e3.Thm_GlobalTheory_TypeSum_sigma_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.TypeSum
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.TypeSum
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {g : Mx n} (hg : g ∈ UJset ε) (x w : H) :
    ⟪x, σ g w⟫_ℂ = ⟪σ g⁻¹ x, w⟫_ℂ := by
  have h := LinearIsometry.inner_map_map ⟨(σ g : H →ₗ[ℂ] H), hσ.2.1 _ hg⟩ (σ g⁻¹ x) w
  have e : σ g (σ g⁻¹ x) = x := by rw [← sigma_mul hσ hg (inv_mem_UJ hg), mul_inv_UJ hg, sigma_one hσ]
  rw [← h]
  exact congrArg (fun z => ⟪z, σ g w⟫_ℂ) e.symm
end GlobalTheory.TypeSum
