-- Prove2me | Theorems.hex_44.hex_48.Thm_P2M_GlobalTheory_ThetaPoint_valAt__pull_g_f477b3465bde
-- name    : P2M_GlobalTheory_ThetaPoint_valAt__pull_g_f477b3465bde
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:59.103077+00:00
-- url     : https://prove2.me/theorems/4448fe79-c1fe-54d3-8f95-659b35c74687
-- title:
--   P2 M Global Theory Theta Point val At  pull g f477b3465bde: P2 M Global Theory Theta Point val At  pull g f477b3465bde
-- statement:
--   The P2 M Global Theory Theta Point val At  pull g f477b3465bde construction uses the P2 M Global Theory Theta Point val At  pull g f477b3465bde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueThetaCharAtPoint.lean#L32-L37

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_ef.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolAVPullbackOfIsLocalRing
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_98.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHalfChar
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueThetaCharAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ThetaPoint
open Matrix ReciprocityTheory.PTheta CanTh
variable {X Y : Scheme.{0}}

theorem P2M_GlobalTheory_ThetaPoint_valAt__pull_g_f477b3465bde (L : LB X) (φ : Y ⟶ X) (x : Sp ℂ ⟶ Y) (J J' : (L.pull φ).ι)
    (h : ⊤ ≤ x ⁻¹ᵁ (L.pull φ).U J) (h' : ⊤ ≤ x ⁻¹ᵁ (L.pull φ).U J') :
    valAt' x ((L.pull φ).U J ⊓ (L.pull φ).U J') ((L.pull φ).g J J').val =
      valAt' (x ≫ φ) (L.U (J PUnit.unit) ⊓ L.U (J' PUnit.unit)) (L.g (J PUnit.unit) (J' PUnit.unit)).val := by sorry

alias «GlobalTheory».«ThetaPoint».«valAt'_pull_g» := P2M_GlobalTheory_ThetaPoint_valAt__pull_g_f477b3465bde
