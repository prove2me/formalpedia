-- Prove2me | Theorems.hex_44.hex_39.Thm_P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928
-- name    : P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:07:20.433647+00:00
-- url     : https://prove2.me/theorems/4439c755-d878-5e06-bc14-42197d2a538d
-- title:
--   P2 M Global Theory Arc Split O  push ff8b978e4928: P2 M Global Theory Arc Split O  push ff8b978e4928
-- statement:
--   The P2 M Global Theory Arc Split O  push ff8b978e4928 construction uses the P2 M Global Theory Arc Split O  push ff8b978e4928 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitOverOfHasArcData.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SplitOverOfHasArcData.lean#L160-L174

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_70.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsIsSemiAbelianIsGt
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_d2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitOverOfHasArcData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcSplit
open CoordToExt TorusCoord
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
variable {D} {R' : Type} [CommRing R'] [IsDomain R'] {D' : DegPre R'}
  {f : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)} {φ : D'.P.A.left ⟶ D.P.A.left}

theorem P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928 (h : IsGrpPullback D'.P.A D.P.A f φ) {y : D.X} {y' : D'.X}
    (hc : (D'.c y').left ≫ φ = f ≫ (D.c y).left) (k : Fin 4) :
    D'.Oφ (𝟙 _) y' k ≫ φ = φ ≫ D.Oφ (𝟙 _) y k := by sorry

alias «GlobalTheory».«ArcSplit».«Oφ_push» := P2M_GlobalTheory_ArcSplit_O__push_ff8b978e4928
