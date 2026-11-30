-- Prove2me | solution 1 for GlobalTheory.ZH.IsoCone.eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:38:10.792312+00:00
-- url     : https://prove2.me/submissions/5690f90f-0075-447b-bb7c-0da7e695e501

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePoints
import Definitions.hex_db.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateCones
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_bd.hex_3c.Thm_GlobalTheory_ZH_ImmSep_eq_of_crd_eq
import Theorems.hex_a0.hex_4d.Thm_GlobalTheory_ZH_ToImm_ext_local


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
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) {H : LB X} {J : Type} {s : J → H.Sec}
    (hH : H.IsLB) (hI : ImmBy p H s Set.univ) (g : X ⟶ X) (hg : g ≫ p = p)
    (h : ∀ (R : Type) [CommRing R] [IsLocalRing R] (y : Sp R ⟶ X) (v : J → R),
      Crd H s y v → Crd H s (y ≫ g) v) : g = 𝟙 X := by
  refine ext_local _ _ fun R _ _ y => ?_
  obtain ⟨v, hv⟩ := crd_exists hH s y
  rw [Category.comp_id]
  exact eq_of_crd_eq k X p H J s _ hH hI R _ _ v (by rw [Category.assoc, hg]) (h R y v hv) hv
end GlobalTheory.ZH.IsoCone
