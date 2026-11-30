-- Prove2me | solution 1 for GlobalTheory.ZH.IsoCone.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:49:59.323458+00:00
-- url     : https://prove2.me/submissions/8ef15c39-ebce-4856-bd71-1b4baca7b5ef

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePoints
import Definitions.hex_db.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateCones
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_e7.hex_da.Thm_GlobalTheory_ZH_IsoCone_eq_id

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.IsoCone
open GlobalTheory.ZH.CrdCalc GlobalTheory.ZH.ImmSep GlobalTheory.ZH.ToImm
namespace GlobalTheory.ZH.IsoCone
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (X X' : Over (Sp K)) [IsIntegral X.left] [IsIntegral X'.left] [IsProper X.hom] [IsProper X'.hom] (H : LB X.left) (H' : LB X'.left) (J : Type) [Fintype J] (s : J → H.Sec) (s' : J → H'.Sec), H.IsLB → H'.IsLB → ImmBy X.hom H s Set.univ → ImmBy X'.hom H' s' Set.univ → cone X.hom H s = cone X'.hom H' s' → ∃ φ : X ≅ X', ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : Sp R ⟶ X.left) (v : J → R), Crd H s y v → Crd H' s' (y ≫ φ.hom.left) v := by
  intro K _ _ X X' _ _ _ _ H H' J _ s s' hH hH' hI hI' hc
  obtain ⟨g, h1, h2⟩ := exists_hom X'.hom X.hom hH' hH hI' hI hc.le
  obtain ⟨g', h1', h2'⟩ := exists_hom X.hom X'.hom hH hH' hI hI' hc.ge
  have e : g ≫ g' = 𝟙 _ := eq_id X.hom hH hI _ (by rw [Category.assoc, h1', h1]) fun R _ _ y v hv => by
    rw [← Category.assoc]
    exact h2' R _ v (h2 R y v hv)
  have e' : g' ≫ g = 𝟙 _ := eq_id X'.hom hH' hI' _ (by rw [Category.assoc, h1, h1']) fun R _ _ y v hv => by
    rw [← Category.assoc]
    exact h2 R _ v (h2' R y v hv)
  exact ⟨Over.isoMk ⟨g, g', e, e'⟩ h1, h2⟩
end GlobalTheory.ZH.IsoCone
