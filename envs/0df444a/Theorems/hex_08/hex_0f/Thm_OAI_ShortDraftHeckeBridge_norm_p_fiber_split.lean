-- Prove2me | Theorems.hex_08.hex_0f.Thm_OAI_ShortDraftHeckeBridge_norm_p_fiber_split
-- name    : OAI.ShortDraftHeckeBridge.norm_p_fiber_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:53:04.069207+00:00
-- url     : https://prove2.me/theorems/080fe024-9ac5-4d1d-a45c-473c711e3b96
-- title:
--   Short Draft Hecke Bridge: norm p fiber split
-- statement:
--   The Short Draft Hecke Bridge construction uses the norm p fiber split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/NormFiberCharacters.lean#L303-L312
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/NormFiberCharacters.lean#L303-L312

import Definitions.hex_0c.hex_00.Def_OAI_NumberTheory_DirichletL_Arithmetic_NormFiberMellin
import Definitions.hex_6e.hex_99.Def_OAI_NumberTheory_DirichletL_Hecke_NormFiberCharacters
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
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open OAI.ShortDraftHeckeBridge

theorem OAI.ShortDraftHeckeBridge.norm_p_fiber_split {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    {I : Ideal O | Ideal.absNorm I = p} =
      (Ideal.span {(p : ℤ)}).primesOver O := by sorry
