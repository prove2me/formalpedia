-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.map_u2082__swap_p2m_b2389802644f
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:45:11.713692+00:00
-- url     : https://prove2.me/submissions/1599d936-56c8-4bc5-b75d-040884421fd1

import Definitions.hex_b1.hex_d5.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F006
import Mathlib.Tactic


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Simple processes and elementary stochastic integral

## Main definitions

- `ElementaryPredictableSet`: the type of elementary predictable sets
- `SimpleProcess`: the type of simple processes, as a Module over ℝ
- `SimpleProcess.toFun`: simple process interpreted as a stochastic process, with a CoeFun instance
- `SimpleProcess.integral`: elementary stochastic integral
- `SimpleProcess.isPredictable`: simple processes are predictable

## Implementation notes

`SimpleProcess` consists of a value function as a `Finsupp`: `value : ι × ι →₀ Ω → E` and a
value at ⊥: `valueBot : Ω → E`. This allows the definition of operations like addition to be
defined naturally.

However, this makes the function `SimpleProcess.toFun` non-injective, so `SimpleProcess` is not
`FunLike`. In other words, two distinct elements `X Y : SimpleProcess E 𝓕` may produce the same
function `(⇑X : ι → Ω → E) = (⇑Y : ι → Ω → E)`.

There are subtleties that are caused by this: for example, by a nonnegative simple
process, we mean `X : SimpleProcess E 𝓕` with `0 ≤ X.valueBot` and `0 ≤ X.value`, which is not the
same as `0 ≤ (⇑X : ι → Ω → E)`.

Similarly, `ElementaryPredictableSet` is a data type that has a coercion to `Set (ι × Ω)`, but
this coercion is not injective, so it is not `SetLike`. This makes it easy to define the indicator
function of an elementary predictable set as a simple process by mapping respective datas
(which is why it also requires disjoint unions).

## TODO

- Generalize instance variables.
-/


open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology



open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
-- Note: separable space is needed for `ContinuousAdd.measurableMul₂` (which has the wrong name)
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}

attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod

namespace ElementaryPredictableSet

                                                                

end ElementaryPredictableSet

open ProbabilityTheory.SimpleProcess

                                        

-- todo: replace the condition on W by IsPredictable

section Module

-- TODO: Mathlib's Finset.measurable_prod is wrong because it is currently an exact duplicate of
-- Finset.measurable_fun_sum; we want the following version instead.

end Module

section ToFun

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Integral

variable {B : E →L[ℝ] F →L[ℝ] G}

-- @[simp] lemma integral_top (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (ω : Ω) :
--     integral B V X ⊤ ω = V.value.sum fun p v ↦ B (v ω) (X p.2 ω - X p.1 ω) := by simp [integral]

end Integral







variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

theorem _root_.solution (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) :
    map₂ B V W = map₂ B.flip W V  := by
  refine ProbabilityTheory.SimpleProcess.ext ?_ ?_
  · rfl
  · show V.value.sum (fun p v => W.value.sum fun q w => Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
        (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then (fun ω => B (v ω) (w ω)) else 0))
      = W.value.sum (fun p v => V.value.sum fun q w => Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
        (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then (fun ω => B.flip (v ω) (w ω)) else 0))
    rw [Finsupp.sum_comm]
    refine Finsupp.sum_congr fun q _ => Finsupp.sum_congr fun p _ => ?_
    rw [sup_comm, inf_comm]
    congr 1
    refine if_congr and_comm ?_ rfl
    rfl


