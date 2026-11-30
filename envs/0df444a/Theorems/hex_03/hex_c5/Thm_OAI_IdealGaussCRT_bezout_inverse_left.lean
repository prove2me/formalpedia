-- Prove2me | Theorems.hex_03.hex_c5.Thm_OAI_IdealGaussCRT_bezout_inverse_left
-- name    : OAI.IdealGaussCRT.bezout_inverse_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:52:04.244225+00:00
-- url     : https://prove2.me/theorems/03c513c9-2a09-4e5b-b9c7-43351328f1e3
-- title:
--   Ideal Gauss CRT: bezout inverse left
-- statement:
--   The Ideal Gauss CRT construction uses the bezout inverse left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/ChineseRemainder.lean#L554-L565
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/ChineseRemainder.lean#L554-L565

import Definitions.hex_7a.hex_4e.Def_OAI_NumberTheory_DirichletL_Arithmetic_EisensteinCoordinates
import Definitions.hex_78.hex_2d.Def_OAI_NumberTheory_DirichletL_GaussSum_ChineseRemainder
set_option autoImplicit false
open OAI
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
noncomputable section
open Finset Complex
open scoped Classical
open scoped Classical
open OAI.IdealGaussCRT
variable {T R S : Type*} [CommRing T] [CommRing R] [CommRing S]

theorem OAI.IdealGaussCRT.bezout_inverse_left {A : Type*} [CommRing A]
    {a b u v : A} (hbez : u * a + v * b = 1) :
    (Ideal.Quotient.mk (Ideal.span {a}) b) *
      (Ideal.Quotient.mk (Ideal.span {a}) v) = 1 := by sorry
