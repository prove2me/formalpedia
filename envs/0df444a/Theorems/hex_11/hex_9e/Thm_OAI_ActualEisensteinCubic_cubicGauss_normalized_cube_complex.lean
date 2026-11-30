-- Prove2me | Theorems.hex_11.hex_9e.Thm_OAI_ActualEisensteinCubic_cubicGauss_normalized_cube_complex
-- name    : OAI.ActualEisensteinCubic.cubicGauss_normalized_cube_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:35:00.814257+00:00
-- url     : https://prove2.me/theorems/119efe4a-0321-4c79-bc33-579898a9f975
-- title:
--   Actual Eisenstein Cubic: cubic Gauss normalized cube complex
-- statement:
--   The Actual Eisenstein Cubic construction uses the cubic Gauss normalized cube complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1234-L1259
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1234-L1259

import Definitions.hex_af.hex_13.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinIdeals
import Definitions.hex_8f.hex_15.Def_OAI_NumberTheory_DirichletL_Mellin_LogProfiles
import Definitions.hex_3e.hex_a6.Def_OAI_NumberTheory_DirichletL_GaussSum_FiniteFourier
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open OAI.ActualEisensteinCubic

theorem OAI.ActualEisensteinCubic.cubicGauss_normalized_cube_complex (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hprimary : lambda ^ 2 ∣ p - 1) :
    (gaussSum ((cubicChar P hgood).ringHomComp ringComplex)
      (AddChar.FiniteField.primitiveChar_to_Complex (O ⧸ P)) /
      (‖ringComplex p‖ : ℂ)) ^ 3 =
      -(ringComplex p) / (‖ringComplex p‖ : ℂ) := by sorry
