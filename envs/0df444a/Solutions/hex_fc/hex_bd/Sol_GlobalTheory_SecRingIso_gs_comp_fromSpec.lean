-- Prove2me | solution 1 for GlobalTheory.SecRingIso.gs_comp_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:27:05.860619+00:00
-- url     : https://prove2.me/submissions/acb5655a-8dca-4ccf-bc20-63236a76c981

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}}
namespace GlobalTheory.SecRingIso
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (r : Z ⟶ Spec Γ(X, U)) (z : Z) (f : Γ(X, U)) :
    gs (r ≫ hU.fromSpec) z U f = gs (𝟙 Z) z ⊤ (r.appTop.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom f)) := by
  have hm : hU.fromSpec (r z) ∈ U := hU.range_fromSpec.le ⟨r z, rfl⟩
  have e := congrArg (fun q => q.hom f) (hU.fromSpec_app_of_le U le_rfl)
  refine (gs_pull r hU.fromSpec z U hm f).symm.trans ((congrArg (gs r z _) e).trans ((gs_res r z le_top hm _).trans ?_))
  refine Eq.trans ?_ (gs_pull (𝟙 Z) r z ⊤ trivial _).symm
  rw [Category.id_comp]
  congr 2
  exact congrArg (fun q => q.hom f) (X.presheaf.map_id _)
end GlobalTheory.SecRingIso
