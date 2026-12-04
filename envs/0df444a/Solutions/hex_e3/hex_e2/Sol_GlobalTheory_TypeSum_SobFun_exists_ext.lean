-- Prove2me | solution 1 for GlobalTheory.TypeSum.SobFun.exists_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:23:54.110027+00:00
-- url     : https://prove2.me/submissions/815281c3-12f2-493c-8915-9692b0f74609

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
namespace SobFun
theorem _root_.solution {ξ : H → ℂ} (h : SobFun ε σ ξ) :
    ∃ ℓ : H →ₗ[ℂ] ℂ, Sobolev₂ (lieSet ε) σ ℓ ∧ ∀ w, Sm ε σ w → ℓ w = ξ w := by
  let f : smooth (Jm ε) σ →ₗ[ℂ] ℂ :=
    { toFun := fun w => ξ w
      map_add' := fun x y => h.1 _ _ x.2 y.2
      map_smul' := fun c x => h.2.1 c _ x.2 }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  have e : ∀ w, Sm ε σ w → g w = ξ w := fun w hw => LinearMap.congr_fun hg ⟨w, hw⟩
  obtain ⟨S, C, hS, hC⟩ := h.2.2
  exact ⟨g, ⟨S, C, hS, fun w hw => by rw [e w hw]; exact hC w hw⟩, e⟩
end SobFun
end GlobalTheory.TypeSum
