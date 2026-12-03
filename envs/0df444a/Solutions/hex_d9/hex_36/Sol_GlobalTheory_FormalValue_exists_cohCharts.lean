-- Prove2me | solution 1 for GlobalTheory.FormalValue.exists_cohCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:07.996476+00:00
-- url     : https://prove2.me/submissions/f2ed1c08-53b4-4981-84e7-dd1d9b4f9db8

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_7c.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_WeightIndep
import Definitions.hex_06.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_PGAppEqZeroIff
import Definitions.hex_aa.hex_55.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtOfSucc
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalValue
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  {S : Type} [CommRing S] {s : Sp S ⟶ Sp R}
variable {U} {g : GtPt D.toPre (Over.mk s)} {x : Sp S ⟶ G.left}
namespace GlobalTheory.FormalValue
theorem _root_.solution [IsLocalRing S] (g : GtPt D.toPre (Over.mk s)) (jM : D.toPre.P.L.ι)
    (hM : ⊤ ≤ basePt g ⁻¹ᵁ D.toPre.P.L.U jM) (α : D.toPre.X) : ∃ jf jt, CohCharts g α jM jf jt := by
  obtain ⟨J, hJ, e⟩ := exists_good D.toPre.P.L D.toPre.P.isLB (cpt S) (fun _ : PUnit.{1} => basePt g) (fun _ => jM)
    (fun _ _ _ => rfl) (fun _ => hM trivial)
  refine ⟨fun a => J (basePt g ≫ D.toPre.famφB α a), fun a => J (coordφ g α a),
    (top_le_iff_cpt _ _).2 (hJ.mem _ _), (top_le_iff_cpt (𝟙 (Sp S)) (LB.wchart D.toPre.P.L (coordφ g α) fun a => J (coordφ g α a))).2
      (Set.mem_iInter.2 fun a => hJ _), ?_⟩
  have c : ∀ a, Sum.elim (fun _ : PUnit.{1} => jM) (Sum.elim (fun a => J (basePt g ≫ D.toPre.famφB α a))
      (fun a => J (coordφ g α a))) a = J (Sum.elim (fun _ : PUnit.{1} => basePt g)
        (Sum.elim (fun a => basePt g ≫ D.toPre.famφB α a) (coordφ g α)) a) := by
    rintro (a | a | a)
    exacts [(e a).symm, rfl, rfl]
  exact fun a b hab => (c a).trans ((congrArg J hab).trans (c b).symm)
end GlobalTheory.FormalValue
