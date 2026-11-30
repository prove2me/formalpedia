-- Prove2me | Theorems.hex_10.hex_e9.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30
-- name    : P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:14:00.220866+00:00
-- url     : https://prove2.me/theorems/10e94a05-2222-5d60-b999-db0920c443c0
-- title:
--   P2 M Global Theory Prim Norm diff  quadratic 456830c5cb30: P2 M Global Theory Prim Norm diff  quadratic 456830c5cb30
-- statement:
--   The P2 M Global Theory Prim Norm diff  quadratic 456830c5cb30 construction uses the P2 M Global Theory Prim Norm diff  quadratic 456830c5cb30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L185-L191

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNorm
open GlobalTheory.MulPull
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {m : A → U}
variable (hc : ∀ x y z, diff₃ m x y z = 1)
include hc

theorem P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30 (w w' : A →* A) (hw : ∀ y, w y * w' y = y)
    (ha : ∀ x y, diff₂ m (w x) y = diff₂ m x (w' y)) (x y z : A) :
    diff₃ (fun x => diff₂ m x (w x)) x y z = 1 := by sorry

alias «GlobalTheory».«PrimNorm».«diff₃_quadratic» := P2M_GlobalTheory_PrimNorm_diff__quadratic_456830c5cb30
