-- Prove2me | solution 1 for MeasureTheory.Filtration.HasLimitProcess.comp_u2082__p2m_304f28090581
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:36.97305+00:00
-- url     : https://prove2.me/submissions/3c914929-78f6-4144-bb19-2147b41470f7

import Definitions.hex_0c.hex_da.Def_SourceProof_304f28090581323f8457709c
import Definitions.hex_38.hex_a2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Kexing Ying, Rémy Degenne
-/

/-!

# Limit of a stochastic process

Under certain assumptions, classical familes of processes such as martingales converge as time
goes to infinity, and several important properties of the process can be inferred from this limit,
so that it is useful to be able to refer to this limit via a definition.
This file thus provides a definition `𝓕.limitProcess X P`, which is the limit of the process `X`
under the measure `P` with an ambient filtration `𝓕`. This is defined for any `X : ι → Ω → E`,
but of course it only makes sense if `X` converges. Moreover, in concrete use cases, `X` will
be strongly adapted to the filtration `𝓕`, so that the limit will be `⨆ t, 𝓕 t`-strongly measurable.
Therefore we define `𝓕.limitProcess X P` to be a `⨆ t, 𝓕 t`-strongly measurable almost everywhere
limit if it exists, and `0` otherwise.

This definition is for example used to phrase the a.e. martingale convergence theorem
`Submartingale.ae_tendsto_limitProcess` where an L¹-bounded submartingale `X` adapted to `𝓕`
converges to `limitProcess X 𝓕 P` `P`-almost everywhere.

In this file we provide the definition and prove basic preservation properties of the limit
under continuous maps.

Because several properties often rely on the fact that the limit exists, we also define a predicate
`HasLimitProcess X 𝓕 P` which states that `X` does converge `P`-almost surely towards a
`⨆ t, 𝓕 t`-strongly measurable function.

-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

open MeasureTheory.Filtration

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
  [TopologicalSpace F] [TopologicalSpace G] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {Z : ι → Ω → F} {g : Ω → E}



/-! ### `HasLimitProcess` predicate -/

theorem solution {f : E → F → G} (hX : HasLimitProcess X 𝓕 P)
    (hZ : HasLimitProcess Z 𝓕 P) (hf : Continuous f.uncurry) :
    HasLimitProcess (fun t ω ↦ f (X t ω) (Z t ω)) 𝓕 P := by
  first
  | exact Prove2MeSourceProof.h_304f28090581323f8457709c
  | apply Prove2MeSourceProof.h_304f28090581323f8457709c <;> assumption
