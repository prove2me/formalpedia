-- Prove2me | solution 1 for leftLim_congr_u0027__p2m_911044c97ae3
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:10:29.647974+00:00
-- url     : https://prove2.me/submissions/d4cb7ccc-393e-41b3-b58d-0ad20ddf70d3

import Mathlib.Tactic
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim


/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

theorem _root_.solution {E : Type*} [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h_ne_bot : 𝓝[<] t ≠ ⊥) (h : f =ᶠ[𝓝[<] t] g) (ht : f t = g t) :
    Function.leftLim f t = Function.leftLim g t  := by
  have : (𝓝[<] t).NeBot := ⟨h_ne_bot⟩
  by_cases hf : ∃ y, Tendsto f (𝓝[<] t) (𝓝 y)
  · obtain ⟨y, hy⟩ := hf
    rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto (hy.congr' h)]
  · have hg : ¬ ∃ y, Tendsto g (𝓝[<] t) (𝓝 y) := fun ⟨y, hy⟩ => hf ⟨y, hy.congr' h.symm⟩
    rw [leftLim_eq_of_not_tendsto f hf, leftLim_eq_of_not_tendsto g hg, ht]


