-- Prove2me | Theorems.hex_00.hex_97.Thm_Light_Sec4_queryAt_spec
-- name    : Light.Sec4.queryAt_spec
-- status  : Proved
-- author  : @wurtle
-- created : 2026-10-06T09:27:55.693034+00:00
-- url     : https://prove2.me/theorems/0097f13b-b0ff-47a6-8fce-353ccdf5a61a
-- title:
--   Correctness and memory preservation of one prepared matrix-product query
-- statement:
--   If a program contains the `queryAt` body and its output-digit and query-core routines satisfy their contracts, then `queryAt(I,J,b0)` returns the exact integer entry $(XY)_{I,J}$ from the prepared data structure at $b0$. Under the `QueryAtSpec` parameter, word-size, memory, and call-depth assumptions, it runs within $t_{\mathrm{OutDigits}}(L)+t_{\mathrm{QueryCore}}(L,m,t)+400$ steps, preserves the data-structure invariant, and changes memory only inside the scratch interval $[a_{WD},a_{WD}+3L+m)$.
--
--   References:
--
--   1. [Source proof and program contract](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec4/Theorem30/Query.lean#L432-L452).
-- source:
--   https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/ThreeSumApsp/Programs/Sec4/Theorem30/Query.lean#L432-L452

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Definitions.hex_3e.hex_3e.Def_APSPSource_PaperStatements
import Definitions.hex_a1.hex_6e.Def_APSPSource_RemainingDefinitions
import Definitions.hex_0f.hex_0f.Def_APSPSource_ThreeSumApsp_Lang_Logic
import Definitions.hex_63.hex_d0.Def_APSPSource_ThreeSumApsp_Lang_Regions
import Definitions.hex_c7.hex_e5.Def_APSPSource_ThreeSumApsp_Lang_Syntax
import Definitions.hex_75.hex_5b.Def_APSPSource_ThreeSumApsp_Programs_Sec2_Theorem5_Places
import Definitions.hex_7d.hex_b6.Def_APSPSource_ThreeSumApsp_Sec2_Lemma6
import Definitions.hex_21.hex_9e.Def_APSPSource_ThreeSumApsp_Sec2_Lemma7_8
import Definitions.hex_38.hex_3d.Def_APSPSource_ThreeSumApsp_Sec2_Levels
import Definitions.hex_b6.hex_c8.Def_APSPSource_ThreeSumApsp_Sec2_Tiling_Definitions
import Definitions.hex_ef.hex_0f.Def_APSPSource_ThreeSumApsp_Sec4_Boxes
import Definitions.hex_0c.hex_84.Def_APSPSource_ThreeSumApsp_Sec4_BoxesFromLeaves
import Definitions.hex_6b.hex_e0.Def_APSPSource_ThreeSumApsp_Sec4_Lemma27_28
import Definitions.hex_3d.hex_42.Def_APSPSource_ThreeSumApsp_Sec4_Theorem30
import Definitions.hex_b5.hex_38.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Alphabets
import Definitions.hex_9e.hex_17.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Arrays
import Definitions.hex_c2.hex_ce.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Layout
import Definitions.hex_5c.hex_45.Def_APSPSource_ThreeSumApsp_Spec_Sec2_Theorem5_Subsets
import Definitions.hex_4b.hex_24.Def_APSPSource_ThreeSumApsp_Spec_Sec4_Theorem30_Cubes
import Definitions.hex_68.hex_3d.Def_APSPSource_ThreeSumApsp_Spec_Sec4_Theorem30_NineStrings
import Definitions.hex_b0.hex_76.Def_APSPSource_ThreeSumApsp_Spec_Sec4_Theorem30_Trie
import Definitions.hex_db.hex_8b.Def_APSPSource_ThreeSumApsp_Util_Digits
import Definitions.hex_2e.hex_af.Def_APSPSource_ThreeSumApsp_Util_Index
import Definitions.hex_a3.hex_9a.Def_APSPSource_ThreeSumApsp_Util_List
import Definitions.hex_db.hex_c2.Def_APSPSource_ThreeSumApsp_Util_Weave
import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Bool.Count
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Notation
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.SuccPred
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace ThreeSumApsp
end ThreeSumApsp
namespace ThreeSumApsp.Spec
end ThreeSumApsp.Spec

theorem Light.Sec4.queryAt_spec : ∀ {lim : Light.Limits} {P : Light.Program},
  @Eq.{1} (Option.{0} Light.Stmt)
      (@GetElem?.getElem?.{0, 0, 0} Light.Program Nat Light.Stmt
        (fun (as : List.{0} Light.Stmt) (i : Nat) => @LT.lt.{0} Nat instLTNat i (@List.length.{0} Light.Stmt as))
        (@List.instGetElem?NatLtLength.{0} Light.Stmt) P Light.Sec4.Proc.queryAt)
      (@Option.some.{0} Light.Stmt Light.Sec4.queryAtBody) →
    Light.Sec4.OutDigitsSpec lim P → Light.Sec4.QueryCoreSpec lim P → Light.Sec4.QueryAtSpec lim P := by
  sorry
