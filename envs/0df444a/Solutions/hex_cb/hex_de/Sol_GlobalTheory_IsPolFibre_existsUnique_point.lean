-- Prove2me | solution 1 for GlobalTheory.IsPolFibre.existsUnique_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:57:41.536669+00:00
-- url     : https://prove2.me/submissions/509aa647-a461-4df2-bb8c-afde7ab3d30f

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
variable {R : Type} [CommRing R]
namespace GlobalTheory
namespace IsPolFibre
theorem _root_.solution {R' : Type} [CommRing R'] {f : R →+* R'} {P : Out.PolAV (Sp R)}
    {P' : Out.PolAV (Sp R')} {φ : P'.A.left ⟶ P.A.left} (h : IsPolFibre f P P' φ)
    (x : Out.baseOver (Sp R) ⟶ P.A) :
    ∃! x' : Out.baseOver (Sp R') ⟶ P'.A, x'.left ≫ φ = spMap f ≫ x.left := by
  have hφ := h.2.1.1
  have w : (spMap f ≫ x.left) ≫ P.A.hom = 𝟙 _ ≫ spMap f := by
    rw [Category.assoc, Over.w x]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  refine ⟨Over.homMk (hφ.lift _ _ w) (hφ.lift_snd _ _ w), hφ.lift_fst _ _ w, fun v' h => ?_⟩
  exact Over.OverMorphism.ext (hφ.hom_ext (h.trans (hφ.lift_fst _ _ w).symm)
    ((Over.w v').trans (hφ.lift_snd _ _ w).symm))
end IsPolFibre
end GlobalTheory
