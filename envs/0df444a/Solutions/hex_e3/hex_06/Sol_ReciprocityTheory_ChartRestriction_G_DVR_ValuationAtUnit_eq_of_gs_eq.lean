-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit.eq_of_gs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:58:35.354217+00:00
-- url     : https://prove2.me/submissions/ab621f77-f2d1-40bf-b05a-7f95ed27d19a

import Definitions.hex_7c.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_CrossGlobal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4e.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationAtUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
theorem _root_.solution {F : Type} [Field F] (z : Spec (CommRingCat.of F)) (c c' : F)
    (h : gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) =
      gs (𝟙 _) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c')) : c = c' := by
  have hz : (𝟙 (Spec (CommRingCat.of F)) : _) z ∈ (⊤ : (Spec (CommRingCat.of F)).Opens) := trivial
  unfold gs at h
  rw [dif_pos hz, dif_pos hz] at h
  have h2 : (Scheme.Hom.app (𝟙 (Spec (CommRingCat.of F))) ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c) =
      (Scheme.Hom.app (𝟙 (Spec (CommRingCat.of F))) ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c') := by
    first
    | exact AlgebraicGeometry.germ_injective_of_isIntegral _ _ hz h
    | exact AlgebraicGeometry.germ_injective_of_isIntegral _ _ _ hz h
    | exact AlgebraicGeometry.germ_injective_of_isIntegral _ hz h
    | exact AlgebraicGeometry.germ_injective_of_isIntegral (Spec (CommRingCat.of F)) h
  have h2' : (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c = (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom c' := by
    first
    | exact h2
    | simpa only [RingHom.id_apply] using h2
    | (simp only [Scheme.Hom.id_app, CommRingCat.hom_id, RingHom.id_apply] at h2; exact h2)
  have h3 := congrArg (fun y => (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom y) h2'
  simpa using h3
end ReciprocityTheory.ChartRestriction.G.DVR.ValuationAtUnit
