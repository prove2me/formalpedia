-- Prove2me | Theorems.hex_43.hex_7a.Thm_GlobalTheory_CompRatModel_actsBy_of_dvd
-- name    : GlobalTheory.CompRatModel.actsBy_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:47:26.673478+00:00
-- url     : https://prove2.me/theorems/437af218-b9cc-5bfd-846a-0008e15ed89d
-- title:
--   Comp Rat Model: acts By of dvd
-- statement:
--   The Comp Rat Model construction uses the acts By of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/CmHostRootComplexEqPmSqrt.lean#L127-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/CmHostRootComplexEqPmSqrt.lean#L127-L136

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign
import Definitions.hex_d1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCmEllipticCurveWithPeriod
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_2d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumSumAndAllSignatures
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_a2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CmHostRootComplexEqPmSqrt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureType
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRatModel
open CompRat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompRatModel.actsBy_of_dvd {C : Curve H} {τ : ℂ ≃+* ℂ} {f : C.P.A.left ⟶ C.P.A.left} {m n : ℕ} (hn : n ≠ 0) (hmn : m ∣ n)
    {s : ℤ × ℤ} (h : C.ActsBy τ f n s) : C.ActsBy τ f m s := by sorry
