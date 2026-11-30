-- Prove2me | Theorems.hex_3c.hex_49.Thm_P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305
-- name    : P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:58.683111+00:00
-- url     : https://prove2.me/theorems/3c491127-1d5e-5ca5-a496-f53fe9c67683
-- title:
--   P2 M Global Theory Torus Ext Char is Lift mult  45b1e4be7305: P2 M Global Theory Torus Ext Char is Lift mult  45b1e4be7305
-- statement:
--   The P2 M Global Theory Torus Ext Char is Lift mult  45b1e4be7305 construction uses the P2 M Global Theory Torus Ext Char is Lift mult  45b1e4be7305 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtensionComplexPointsEqCharacters.lean#L171-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorusExtensionComplexPointsEqCharacters.lean#L171-L175

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {D : Out.DegPre ℂ} {g : ℕ} (u : HolUnif D.P.A D.P.L g)
variable {u} {ct : D.X →+ (Fin g → ℂ)}

theorem P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305 (hc : ∀ x, u.ex (ct x) = D.c x) (z : Fin g → ℂ) (x x' : D.X) :
    IsLift u (Y := Sp ℂ) (Sum.elim (Out.DegPre.gtφ D ℂ (pt u z) x) (Out.DegPre.gtφ D ℂ (pt u z) x'))
      (𝟙 _) (Sum.elim ![ct x + z, ct x, z, 0] ![ct x' + z, ct x', z, 0]) := by sorry

alias «GlobalTheory».«TorusExtChar».«isLift_mult'» := P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305
