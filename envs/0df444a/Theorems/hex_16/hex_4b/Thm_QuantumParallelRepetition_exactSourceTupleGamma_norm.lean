-- Prove2me | Theorems.hex_16.hex_4b.Thm_QuantumParallelRepetition_exactSourceTupleGamma_norm
-- name    : QuantumParallelRepetition.exactSourceTupleGamma_norm
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-08-10T03:50:53.104191+00:00
-- url     : https://prove2.me/theorems/164be649-9e0b-429e-ae37-8d2d5c1d9b30
-- title:
--   The source-tuple state $\Gamma$ is a unit vector
-- statement:
--   Fix a game $G$, a repetition count $n$, a strategy $S$ for $G^{n}$ and a conditioned set $D \subseteq [n]$, and let $d = |I|$ be the cardinality of the global history index set. A *locally sampleable tuple* is a quadruple $t = (i, x, y, r)$ consisting of a remaining coordinate $i \notin D$, questions $x \in X$ and $y \in Y$, and a history flag $r$. To such a $t$ one associates the bipartite vector $\Gamma_t \in \mathbb{C}^{\mathrm{Fin}\,d \times \mathrm{Fin}\,d}$ obtained from the normalized padded purification vector attached to the flag $r$ and Alice's question $x$, tagged into the $r$-block of the global space and re-indexed by $\mathrm{Fin}\,d$; in particular it depends on $t$ only through $r$ and $x$. The theorem states that $\|\Gamma_t\| = 1$ for every such $t$, so that each $\Gamma_t$ is a legitimate bipartite pure state.
-- source:
--   OpenAI, ten-proofs, QuantumParallelRepetition.lean, https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/QuantumParallelRepetition.lean#L29309-L29315

import Definitions.hex_29.hex_66.Def_quantum_parallel_repetition_game
import Definitions.hex_90.hex_52.Def_qpr_core_18
import Theorems.hex_6f.hex_c9.Thm_QuantumParallelRepetition_exactAlicePurificationFamily_posSemidef
import Theorems.hex_df.hex_dd.Thm_QuantumParallelRepetition_exactBobPurificationFamily_posSemidef
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.AEEqFun
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

open QuantumParallelRepetition
open scoped ComplexOrder Matrix BigOperators InnerProductSpace
open Complex Matrix Finset
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
attribute [local instance] Classical.propDecidable
variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

theorem QuantumParallelRepetition.exactSourceTupleGamma_norm
    (G : Game X Y A B) (n : ℕ) (S : Strategy (G.repeat n))
    (D : Finset (Fin n))
    (t : ExactLocallySampleableTuple X Y A B D) :
    ‖exactSourceTupleGamma G n S D t‖ = 1 := by sorry
