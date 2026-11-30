-- Prove2me | Theorems.hex_07.hex_6d.Thm_OAI_ActualEisensteinCubic_finiteSquarefreeRow_pair_sum_mobius
-- name    : OAI.ActualEisensteinCubic.finiteSquarefreeRow_pair_sum_mobius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:47:48.146926+00:00
-- url     : https://prove2.me/theorems/076dec62-bb46-415e-82b3-5f2d37dec32e
-- title:
--   Actual Eisenstein Cubic: finite Squarefree Row pair sum mobius
-- statement:
--   The Actual Eisenstein Cubic construction uses the finite Squarefree Row pair sum mobius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/SecondPoissonScale.lean#L278-L312
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/SecondPoissonScale.lean#L278-L312

import Definitions.hex_5c.hex_da.Def_OAI_NumberTheory_DirichletL_PrimeRows_NormFiberExtraction
import Definitions.hex_de.hex_e8.Def_OAI_NumberTheory_DirichletL_GaussSum_SecondPoissonScale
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
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open OAI.ActualEisensteinCubic

theorem OAI.ActualEisensteinCubic.finiteSquarefreeRow_pair_sum_mobius
    {ι : Type*} [DecidableEq ι]
    (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hgood : ∀ i, (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger - 1 ∉ P i)
    (S T : Finset ι) (R : Finset O) (V : O → ℂ) :
    (∑ u ∈ R, V u * star (finiteSquarefreeRow P hgood S u) *
      finiteSquarefreeRow P hgood T u) =
      ∑ E ∈ (S ∩ T).powerset, (-1 : ℂ) ^ E.card *
        ∑ u ∈ R.filter (fun u => ∀ i ∈ E, u ∈ P i),
          V u * star (finiteSquarefreeRow P hgood (S \ T) u) *
            finiteSquarefreeRow P hgood (T \ S) u := by sorry
