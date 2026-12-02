-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.graphIdeal_isArithVar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:12:51.064156+00:00
-- url     : https://prove2.me/submissions/4fd289c5-b24d-45b9-9c4a-c1172614fd97

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_b7.hex_cd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isMultiHomogIdeal_graphIdeal
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Giv_imageZ_graphIdeal
import Theorems.hex_48.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isRelevant_graphIdeal
import Theorems.hex_66.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isHorizontal_graphIdeal
import Theorems.hex_85.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_ringKrullDim_graphIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K₂ : Type) [Fintype K₂]
    (ι₂ : K₂ → Type) [∀ k, Fintype (ι₂ k)] (P : Ideal (MRing ι)) (d : ℕ) (g : (Σ k, ι₂ k) → MRing ι)
    (δ : K₂ → K → ℕ), IsArithVar P d → (∀ q, IsMultiHomog (g q) (δ q.1)) → (∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) →
    IsArithVar (graphIdeal P g) d ∧ imageZ inlV (graphIdeal P g) = P := by
  intro K _ ι _ K₂ _ ι₂ _ P d g δ hP hg hne
  obtain ⟨hK, ⟨hprime, hmh, hrel⟩, hhor, -⟩ := id hP
  have := hprime
  refine ⟨⟨?_, ⟨RingHom.ker_isPrime _, isMultiHomogIdeal_graphIdeal hmh hg, isRelevant_graphIdeal hrel hne⟩,
    isHorizontal_graphIdeal hhor g, ringKrullDim_graphIdeal hP hne⟩, imageZ_graphIdeal P g⟩
  exact hK.elim fun k => ⟨.inl k⟩
end GlobalTheory.CompanionTheory.Ar.Giv
