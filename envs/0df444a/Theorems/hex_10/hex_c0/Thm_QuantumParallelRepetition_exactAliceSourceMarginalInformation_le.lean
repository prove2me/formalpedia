-- Prove2me | Theorems.hex_10.hex_c0.Thm_QuantumParallelRepetition_exactAliceSourceMarginalInformation_le
-- name    : QuantumParallelRepetition.exactAliceSourceMarginalInformation_le
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-11T10:38:46.829136+00:00
-- url     : https://prove2.me/theorems/10c09741-24b2-4743-ab2e-5424e426f01b
-- title:
--   Alice's marginal information is at most the postselection log-cost per remaining coordinate
-- statement:
--   Fix a strategy $S$ for $G^n$ and a conditioned set $D\subseteq\{1,\dots,n\}$ with $m=n-|D|\ge 1$ remaining coordinates and positive postselection mass $p_D$. Let $P$ be the law of Alice's question tuple $x\in X^{n}$ under the outcome distribution conditioned on winning every coordinate of $D$, and let $P_i$ be its $i$-th coordinate marginal; let $\mu_X$ be the question marginal of $G$ on $X$. Alice's source marginal information, which equals the uniform average $\frac1m\sum_{i\notin D}D(P_i\,\|\,\mu_X)$ of the coordinatewise relative entropies, satisfies $$\text{(Alice marginal information)}\ \le\ \frac{\log(1/p_D)}{m}.$$ The bound holds for every base history flag, i.e. it does not depend on the reference flag used to define the quantity.
-- source:
--   OpenAI, ten-proofs, QuantumParallelRepetition.lean, https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/QuantumParallelRepetition.lean#L47772-L47819

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Definitions.hex_36.hex_8e.Def_qpr_core_23
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Topology.Defs.Filter

open QuantumParallelRepetition
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 2048
open QuantumParallelRepetition.Pinsker
open QuantumParallelRepetition.ClassicalInformation
attribute [local instance] Classical.propDecidable
variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem QuantumParallelRepetition.exactAliceSourceMarginalInformation_le
    (G : Game X Y A B) (n : ℕ) (S : Strategy (G.repeat n))
    (D : Finset (Fin n))
    (remaining : 0 < (Finset.univ \ D).card)
    (positive : 0 < repeatedPostselectionMass G n S D)
    (base : ExactHistoryFlag X Y A B D) :
    exactAliceSourceMarginalInformation G n S D base ≤
      postselectionLogCost G n S D /
        ((Finset.univ \ D).card : ℝ) := by sorry
