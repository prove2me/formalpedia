-- Prove2me | solution 1 for GlobalTheory.ZH.TorsionSection.exists_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:44:23.227582+00:00
-- url     : https://prove2.me/submissions/5aca9280-2b2f-4399-af50-2c9681e209f1

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermuteStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Theorems.hex_90.hex_99.Thm_GlobalTheory_ZH_OpenPart_isOpen_supI_subset
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_ZH_RatModel_Div_of_specializes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionSection
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.TorsionSection
theorem _root_.solution (hj : JacobsonSpace M.Z) (z : M.Z) :
    ∃ z' : M.Z, IsClosed ({z'} : Set M.Z) ∧ z ⤳ z' ∧ S.HH M z' = S.HH M z := by
  obtain ⟨z', ⟨h1, h2⟩, h3⟩ := nonempty_inter_closedPoints
    (Z := {z' | S.supI M z ⊆ S.supI M z'} ∩ closure {z}) ⟨z, fun _ h => h, subset_closure rfl⟩
    ((OpenPart.isOpen_supI_subset z).isLocallyClosed.inter isClosed_closure.isLocallyClosed)
  have hs : z ⤳ z' := specializes_iff_mem_closure.2 h2
  refine ⟨z', h3, hs, congrArg AddSubgroup.closure (Set.Subset.antisymm (fun _ h => ?_) h1)⟩
  exact RatModel.Div.of_specializes h hs
end GlobalTheory.ZH.TorsionSection
