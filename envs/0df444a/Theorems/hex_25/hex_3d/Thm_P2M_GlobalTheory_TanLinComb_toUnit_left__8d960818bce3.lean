-- Prove2me | Theorems.hex_25.hex_3d.Thm_P2M_GlobalTheory_TanLinComb_toUnit_left__8d960818bce3
-- name    : P2M_GlobalTheory_TanLinComb_toUnit_left__8d960818bce3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:40:19.759783+00:00
-- url     : https://prove2.me/theorems/253d8fe5-0114-5b44-a322-883d57001657
-- title:
--   P2 M Global Theory Tan Lin Comb to Unit left  8d960818bce3: P2 M Global Theory Tan Lin Comb to Unit left  8d960818bce3
-- statement:
--   The P2 M Global Theory Tan Lin Comb to Unit left  8d960818bce3 construction uses the P2 M Global Theory Tan Lin Comb to Unit left  8d960818bce3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L251-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorOfDualPointAdditiveLieComb.lean#L251-L252

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]

theorem P2M_GlobalTheory_TanLinComb_toUnit_left__8d960818bce3 (T : Over (Sp R)) : (toUnit T).left = T.hom := by sorry

alias «GlobalTheory».«TanLinComb».«toUnit_left'» := P2M_GlobalTheory_TanLinComb_toUnit_left__8d960818bce3
