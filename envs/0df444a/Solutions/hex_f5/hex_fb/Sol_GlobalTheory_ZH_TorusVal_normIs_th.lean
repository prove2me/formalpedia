-- Prove2me | solution 1 for GlobalTheory.ZH.TorusVal.normIs_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:44:10.930148+00:00
-- url     : https://prove2.me/submissions/66ef4e36-1405-4431-85cf-a1e43760f68c

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Theorems.hex_52.hex_52.Thm_GlobalTheory_ZH_TorusVal_normIs_int
import Theorems.hex_32.hex_b2.Thm_GlobalTheory_ZH_TorusVal_tf_hom
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorusVal
open GlobalTheory.ZH.GeoModel ReciprocityTheory.ChartRestriction.G.DVR
variable {p : ℕ} [Fact p.Prime]
variable {z : Sp (PadicAlgCl p)}
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
  {ρ : S.Real} {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.TorusVal
theorem _root_.solution (x x' y : TF (R := u.V) (PadicAlgCl p) ⟶ u.D.toPre.P.A) {J} (hJ : u.IntGood J) :
    NormIs z (th u.D.toPre (T := TF (R := u.V) (PadicAlgCl p)) z J x x' y) 1 := by
  let T : Over (Sp u.V) := Over.mk (spMap u.j)
  let i₀ : TF (R := u.V) (PadicAlgCl p) ⟶ T := Over.homMk (gPt p) tf_hom.symm
  have ex : ∀ b : TF (R := u.V) (PadicAlgCl p) ⟶ u.D.toPre.P.A, ∃ m : T ⟶ u.D.toPre.P.A, i₀ ≫ m = b := fun b => by
    obtain ⟨ψ, h1, h2⟩ := exists_ext u b
    exact ⟨Over.homMk ψ h1, Over.OverMorphism.ext h2⟩
  obtain ⟨m, hm⟩ := ex x
  obtain ⟨m', hm'⟩ := ex x'
  obtain ⟨n, hn⟩ := ex y
  refine normIs_int (φ := thφ u.D.toPre.P.A (x3 u.D.toPre.P.A)) (ε := thε) u.D.toPre.cub.t
    (lift m (lift m' n)).left (fun k => ?_) ?_ hJ
  · exact (congrArg _ (Over.w (psum _ _ _))).trans (Over.w _)
  · show i₀.left ≫ _ = _
    rw [← Over.comp_left, comp_lift, comp_lift, hm, hm', hn]
end GlobalTheory.ZH.TorusVal
