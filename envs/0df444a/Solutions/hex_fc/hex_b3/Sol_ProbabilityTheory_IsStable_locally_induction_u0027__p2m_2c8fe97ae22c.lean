-- Prove2me | solution 1 for ProbabilityTheory.IsStable.locally_induction_u0027__p2m_2c8fe97ae22c
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:25:16.106773+00:00
-- url     : https://prove2.me/submissions/4f89f253-00bf-489d-b064-e33a798c9b7f

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_28.hex_d6.Thm_ProbabilityTheory_IsStable_locally_locally_iff_u0027__p2m_f84135b7c836


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [NoMaxOrder ι] [Zero E]
theorem solution [IsRightContinuous 𝓕]
    (hq : IsStable 𝓕 q) (hpq : ∀ Y, p Y → Locally q 𝓕 Y P) (hpX : Locally p 𝓕 X P) :
    Locally q 𝓕 X P :=
  (ProbabilityTheory.IsStable.locally_locally_iff_u0027__p2m_f84135b7c836 hq).1 <| hpX.mono hpq
