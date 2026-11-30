-- Prove2me | Theorems.hex_45.hex_f3.Thm_OAI_TalagrandDiscreteConvexity_familyMeasure_unionFamily_label_lower
-- name    : OAI.TalagrandDiscreteConvexity.familyMeasure_unionFamily_label_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T16:18:55.778332+00:00
-- url     : https://prove2.me/theorems/45f37ffa-b145-44a1-9313-9ee04f6e023d
-- title:
--   Unions of $L$ members have large measure at density $Lp$
-- statement:
--   Let $X$ be a finite ground set. A family is a finite set of subsets of $X$; $\mu_p(\mathcal{D})=\sum_{S\in\mathcal{D}}p^{|S|}(1-p)^{|X\setminus S|}$ is its $p$-biased measure. $\mathcal{D}^{\cup k}$ is the family of unions of $k$ members of $\mathcal{D}$ (repetitions allowed), and $\mathcal{E}_k(\mathcal{D})$ is the family of sets contained in no such union. Let $L\in\mathbb{N}$ and $p\ge0$ with $Lp\le1$. Then for every family $\mathcal{D}$,
--   $$
--   \mu_{Lp}\bigl(\mathcal{D}^{\cup L}\bigr)\ge1-L\bigl(1-\mu_p(\mathcal{D})\bigr) .
--   $$
--
--   If $\mathcal{D}$ has measure close to $1$ at density $p$, then the unions of $L$ members have measure at least $\frac12$ at the larger density $Lp$. The half-density theorem can then be applied at density $Lp$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/DiscreteConvexity/LabelCoupling.lean#L149-L165

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Definitions.hex_a3.hex_df.Def_TalagrandDiscreteConvexity
import Definitions.hex_54.hex_83.Def_OAI_Combinatorics_DiscreteConvexity_Model
import Definitions.hex_6d.hex_e7.Def_OAI_Combinatorics_DiscreteConvexity_Basic
import Definitions.hex_f4.hex_ba.Def_OAI_Combinatorics_DiscreteConvexity_DyadicBins
import Definitions.hex_4a.hex_5a.Def_OAI_Combinatorics_DiscreteConvexity_FiniteFibers
import Definitions.hex_33.hex_57.Def_OAI_Combinatorics_DiscreteConvexity_Bins
import Definitions.hex_6d.hex_4e.Def_OAI_Combinatorics_DiscreteConvexity_CoveringBasic
import Definitions.hex_92.hex_3b.Def_OAI_Combinatorics_DiscreteConvexity_CoveringSampledFamilies
import Definitions.hex_a5.hex_fc.Def_OAI_Combinatorics_DiscreteConvexity_FiniteProbability
import Definitions.hex_aa.hex_90.Def_OAI_Combinatorics_DiscreteConvexity_Bernoulli
import Definitions.hex_d5.hex_2a.Def_OAI_Combinatorics_DiscreteConvexity_CoveringResidualTuples
import Definitions.hex_1e.hex_24.Def_OAI_Combinatorics_DiscreteConvexity_CoveringNumericalBounds
import Definitions.hex_b5.hex_89.Def_OAI_Combinatorics_DiscreteConvexity_FourierWeights
import Definitions.hex_10.hex_e7.Def_OAI_Combinatorics_DiscreteConvexity_SignedArrays
import Definitions.hex_1c.hex_a1.Def_OAI_Combinatorics_DiscreteConvexity_ProductProbability
import Definitions.hex_65.hex_04.Def_OAI_Combinatorics_DiscreteConvexity_LabelCoupling

open OAI OAI.TalagrandDiscreteConvexity
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem OAI.TalagrandDiscreteConvexity.familyMeasure_unionFamily_label_lower (L : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (hLp : (L : ℝ) * p ≤ 1) (D : Family α) :
    1 - (L : ℝ) * (1 - familyMeasure p D) ≤
      familyMeasure ((L : ℝ) * p) (unionFamily L D) := by sorry
