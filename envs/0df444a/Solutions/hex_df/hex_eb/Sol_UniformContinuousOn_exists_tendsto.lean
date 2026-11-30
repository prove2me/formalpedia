-- Prove2me | solution 1 for UniformContinuousOn.exists_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:37:43.724037+00:00
-- url     : https://prove2.me/submissions/a50a0b3c-29a7-49a6-9c5b-d339c00fc9f8

import Definitions.hex_2d.hex_b1.Def_SourceProof_62dfde857e76a0eeed3ee854

import Definitions.hex_ef.hex_6a.Def_BrownianMotion_Auxiliary_Topology_F000
import Definitions.hex_da.hex_ed.Def_BrownianMotion_Auxiliary_Topology_F001
import Definitions.hex_33.hex_62.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F002
import Definitions.hex_f3.hex_0c.Def_BrownianMotion_Continuity_LimitModification_F002
import Definitions.hex_d2.hex_65.Def_BrownianMotion_Continuity_LimitModification_F003
import Definitions.hex_f5.hex_47.Def_BrownianMotion_Gaussian_StochasticProcesses_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Asymptotics

section aux

theorem solution {α β : Type*} [UniformSpace α] [FirstCountableTopology α]
    [UniformSpace β] [CompleteSpace β] {s t : Set α} (hs : Dense s) (ht : IsOpen t)
    {f : s → β} (hf : UniformContinuousOn f {x | ↑x ∈ t}) (a : α) (ha : a ∈ t) :
    ∃ c, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 c) := by
  first
  | exact Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854
  | apply Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854 <;> assumption

