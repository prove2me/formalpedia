-- Prove2me | solution 1 for GlobalTheory.ArchMetricCompare.cj_isAH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:38:24.836859+00:00
-- url     : https://prove2.me/submissions/3da8d661-8451-4fb0-aaec-ae71a50b4561

import Mathlib
import Definitions.hex_b8.hex_e7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArchimedeanUniqueness_MetricDef
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_L2SquaredNorms
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_ArchMetricCompare_star_form
import Theorems.hex_dd.hex_e5.Thm_GlobalTheory_ArchMetricCompare_hermSq_star
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (hA : u.IsAH Hm χ) :
    (cjUnif h u).IsAH (Hm.map star) fun l => star (χ ⟨star l.1, l.2⟩) := by
  refine ⟨hA.1.map star fun _ => rfl, fun z hz => (hA.2.1 _ (star_ne_zero.2 hz)).trans_eq (hermSq_star Hm z).symm,
    fun l => (norm_star _).trans (hA.2.2.1 _), fun l j z hj => ?_⟩
  have e := congrArg star (hA.2.2.2 ⟨star l.1, l.2⟩ j (star z) ((cj_le_pull h _ j).1 hj))
  refine e.trans ?_
  rw [star_mul', star_mul', ← star_form, ← star_form, ← star_add z]
  congr 2
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat]
end GlobalTheory.ArchMetricCompare
