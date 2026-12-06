-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.coset_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:03.234198+00:00
-- url     : https://prove2.me/submissions/9b70a17b-4990-4846-82ed-3aa086737a3b

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_c7.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaCosetLabels
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_ThetaObjCompare_sameCoset_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
variable {g n N' : ℕ} {R : Type} [CommRing R]
theorem solution (h : n ∣ N') (hN : N' ≠ 0) (v : Ix g (N' ^ 2) → R) (q : Ideal R) :
    Coset n N' v q ↔ ∀ c, ∃ a, SameCoset n N' a c ∧ v (labEquiv g _ a) ∉ q := by
  simp only [sameCoset_iff h hN]
  refine ⟨fun H c => ?_, fun H a => ?_⟩
  · obtain ⟨d, hd⟩ := H (labEquiv g _ c)
    exact ⟨_, ⟨(labEquiv g _).symm d, rfl⟩, by simpa only [map_add, map_nsmul, AddEquiv.apply_symm_apply] using hd⟩
  · obtain ⟨_, ⟨d, rfl⟩, hd⟩ := H ((labEquiv g _).symm a)
    exact ⟨labEquiv g _ d, by simpa only [map_add, map_nsmul, AddEquiv.apply_symm_apply] using hd⟩
