-- Prove2me | solution 1 for GlobalTheory.Raynaud.parts_splitTorus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:20:31.289806+00:00
-- url     : https://prove2.me/submissions/2bd67644-62e1-41c8-9b71-4fdc2e64e12a

import Mathlib
import Definitions.hex_a8.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ConstGen
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Theorems.hex_41.hex_c2.Thm_GlobalTheory_Raynaud_isFiniteFlatSubgroup_torsion
import Theorems.hex_bf.hex_ec.Thm_GlobalTheory_Raynaud_liesIn_torsion_fibre
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Raynaud_isFinitePart_torsion
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a2.hex_c7.Thm_GlobalTheory_Diag_flat_mulN
import Theorems.hex_9a.hex_ff.Thm_GlobalTheory_Diag_isFinite_mulN
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Raynaud
variable {S : Scheme.{0}}
variable {V : Type} [CommRing V]
namespace GlobalTheory.Raynaud
theorem _root_.solution [IsLocalRing V] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {n : ℕ} (hn : n ≠ 0) :
    IsFinitePart n (torsion.ι (splitTorus (Sp V) X) n) ∧ IsTorusPart n (torsion.ι (splitTorus (Sp V) X) n) := by
  have a₁ := Diag.isFinite_mulN (Sp V) X hn
  have a₂ := Diag.flat_mulN (Sp V) X hn
  have sq := (IsPullback.of_hasPullback (mulN (splitTorus (Sp V) X) n) η[splitTorus (Sp V) X]).map (Over.forget _)
  have e : (torsion (splitTorus (Sp V) X) n).hom =
      (pullback.snd (mulN (splitTorus (Sp V) X) n) η[splitTorus (Sp V) X]).left :=
    ((Category.comp_id _).symm.trans (Over.w _)).symm
  have h₁ : IsFinite (torsion (splitTorus (Sp V) X) n).hom := by
    rw [e]; exact MorphismProperty.of_isPullback sq a₁
  have h₂ : Flat (torsion (splitTorus (Sp V) X) n).hom := by
    rw [e]; exact MorphismProperty.of_isPullback sq a₂
  refine ⟨isFinitePart_torsion _ n h₁ h₂, isFiniteFlatSubgroup_torsion _ n h₁ h₂, _, inferInstance,
    IsLocalRing.residue V, inferInstance, Diag.torusExtension _ X _, fun Y y => ?_⟩
  rw [liesIn_torsion_fibre]
  exact ⟨fun h => ⟨h, y ≫ (Diag.baseChangeIso _ X).hom, (Category.assoc _ _ _).trans
    ((congrArg (y ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))⟩, fun h => h.1⟩
end GlobalTheory.Raynaud
