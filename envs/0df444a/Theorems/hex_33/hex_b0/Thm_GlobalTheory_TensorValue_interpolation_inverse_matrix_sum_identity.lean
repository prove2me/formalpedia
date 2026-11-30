-- Prove2me | Theorems.hex_33.hex_b0.Thm_GlobalTheory_TensorValue_interpolation_inverse_matrix_sum_identity
-- name    : GlobalTheory.TensorValue.interpolation_inverse_matrix_sum_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:56:40.317871+00:00
-- url     : https://prove2.me/theorems/33b065b1-17ab-5d1c-83ba-57497d4df322
-- title:
--   Tensor Value: interpolation inverse matrix sum identity
-- statement:
--   The Tensor Value construction uses the interpolation inverse matrix sum identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L253-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorValueOfTriangularLaw.lean#L253-L257

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM

theorem GlobalTheory.TensorValue.interpolation_inverse_matrix_sum_identity {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (A : Matrix ι ι K) (hA : IsUnit A)
    (c F : ι → K) : ∑ k, (∑ i, c i * A i k) * ∑ j, A⁻¹ k j * F j = ∑ i, c i * F i := by sorry
