-- Prove2me | Theorems.hex_45.hex_b6.Thm_OAI_ActualEisensteinCubic_cubicJacobi_eq_neg_primary_generator_of_principal
-- name    : OAI.ActualEisensteinCubic.cubicJacobi_eq_neg_primary_generator_of_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:19:28.802196+00:00
-- url     : https://prove2.me/theorems/45b63954-dec4-4201-86bf-4f208878f900
-- title:
--   Actual Eisenstein Cubic: cubic Jacobi eq neg primary generator of principal
-- statement:
--   The Actual Eisenstein Cubic construction uses the cubic Jacobi eq neg primary generator of principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1030-L1059
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/FiniteFourier.lean#L1030-L1059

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

theorem OAI.ActualEisensteinCubic.cubicJacobi_eq_neg_primary_generator_of_principal (P : Ideal O) [P.IsMaximal]
    (hgood : lambda ∉ P) (p : O) (hP : P = Ideal.span {p})
    (hprimary : lambda ^ 2 ∣ p - 1) :
    jacobiSum (cubicChar P hgood) (cubicChar P hgood) = -p := by sorry
