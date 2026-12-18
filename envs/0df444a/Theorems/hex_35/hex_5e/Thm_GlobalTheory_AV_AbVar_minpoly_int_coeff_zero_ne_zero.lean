-- Prove2me | Theorems.hex_35.hex_5e.Thm_GlobalTheory_AV_AbVar_minpoly_int_coeff_zero_ne_zero
-- name    : GlobalTheory.AV.AbVar.minpoly_int_coeff_zero_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T22:58:24.716849+00:00
-- url     : https://prove2.me/theorems/355e4b72-5d3c-582f-9669-2e02a17174fd
-- title:
--   Ab Var: minpoly int coeff zero ne zero
-- statement:
--   The Ab Var construction uses the minpoly int coeff zero ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormNatAbsEqMinpolyCoeffZeroPow.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormNatAbsEqMinpolyCoeffZeroPow.lean#L23-L31

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
import Definitions.hex_3f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharpolyTateDetDegreeTraceStatement
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_0d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyDvdPowFinrankOfAevalEqZero
import Definitions.hex_49.hex_83.Def_ReciprocityTheory_ReductiveGroups_Lattices_LatUnrCharA
import Definitions.hex_ab.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormNatAbsEqMinpolyCoeffZeroPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Polynomial NumberField IsDedekindDomain AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.HT
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.minpoly_int_coeff_zero_ne_zero {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    (minpoly ℤ x).coeff 0 ≠ 0 := by sorry
