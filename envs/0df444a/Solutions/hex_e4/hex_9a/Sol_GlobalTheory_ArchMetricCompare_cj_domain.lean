-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.cj_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:22.306333+00:00
-- url     : https://prove2.me/submissions/af968e30-eb87-4b85-a8a4-5d26f2ff2191

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_5f.hex_6a.Thm_GlobalTheory_ArchMetricCompare_measurePreserving_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchMetricCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt.Arch GlobalTheory.IndefiniteRowSideFullHecke.L2SquaredNorms
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {A A' : Over (Sp ℂ)} [GrpObj A] [GrpObj A'] {ψ : A'.left ⟶ A.left} (h : IsGrpPullback A' A cj ψ)
variable {X : Scheme.{0}} {L : LB X} {φ : A.left ⟶ X} {g : ℕ} (u : HolUnif A (L.pull φ) g)
namespace GlobalTheory.ArchMetricCompare
theorem _root_.solution {Fd : Set (Fin g → ℂ)} (hF : IsAddFundamentalDomain u.Λ Fd volume) :
    IsAddFundamentalDomain (cjUnif h u).Λ (star ⁻¹' Fd) volume := by
  refine hF.preimage_of_equiv measurePreserving_star.quasiMeasurePreserving
    (e := fun l => ⟨star l.1, show star (star l.1) ∈ u.Λ by rw [star_star]; exact l.2⟩) ⟨fun a b e => ?_, fun l => ?_⟩
    fun l z => ?_
  · exact Subtype.ext (star_injective (congrArg Subtype.val e))
  · exact ⟨⟨star l.1, l.2⟩, Subtype.ext (star_star _)⟩
  · change star (star l.1 + z) = l.1 + star z
    rw [star_add, star_star]
end GlobalTheory.ArchMetricCompare
