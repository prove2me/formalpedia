-- Prove2me | solution 1 for GlobalTheory.ZH.isMaximal_comap_maximalIdeal_OO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:44:27.278214+00:00
-- url     : https://prove2.me/submissions/ded8947c-c927-4c92-bee7-7087be09007c

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Theorems.hex_33.hex_87.Thm_GlobalTheory_ZH_isIntegral_int_residueField_OO
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.Points IsLocalRing
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.ZH
theorem _root_.solution {A : Type*} [CommRing A] (φ : A →+* OO p) :
    ((maximalIdeal (OO p)).comap φ).IsMaximal := by
  have h : ((residue (OO p)).comp φ).IsIntegral := by
    refine RingHom.IsIntegral.tower_top (Int.castRingHom A) _ ?_
    rw [RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]
    exact isIntegral_int_residueField_OO
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ h ⊥
  rwa [← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot, ker_residue] at this
end GlobalTheory.ZH
