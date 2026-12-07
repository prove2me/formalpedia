-- Prove2me | solution 2 for GlobalTheory.FN.powerSeries_map_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:51:59.062018+00:00
-- url     : https://prove2.me/submissions/fe39c96a-3803-4250-8148-6a88f7022552

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_b1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDeltaQExpansionIntegralityStatement
import Definitions.hex_12.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUniqueStatement
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionCoeffsInSubringRingClosedStatement
import Definitions.hex_58.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinAlgebraicPowerSeriesCoeffClosureStatement
import Definitions.hex_29.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOverJInvariantOfHasSomeLevelOverStatement
import Definitions.hex_25.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolynomialRelationPassesToQExpansionsStatement
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffsMemFinitelyGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.FN
theorem solution {Ω : Type} [Field Ω] (ε : Ω →+* ℂ) (g : ℕ → Ω) :
    PowerSeries.map ε (PowerSeries.mk g) = PowerSeries.mk fun k => ε (g k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
