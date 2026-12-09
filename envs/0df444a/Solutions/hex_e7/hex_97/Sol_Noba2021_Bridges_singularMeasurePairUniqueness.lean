-- Prove2me | solution 1 for Noba2021.Bridges.singularMeasurePairUniqueness
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:58.704564+00:00
-- url     : https://prove2.me/submissions/247cadba-92ee-4274-8c54-c67145fb30e3

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem component_le {α : Type} [MeasurableSpace α] {μ ν ρ τ : Measure α}
    (h : μ + τ = ρ + ν) (hs : μ ⟂ₘ ν) : μ ≤ ρ := by
  obtain ⟨s,hsm,hμ,hν⟩ := hs
  refine Measure.le_iff.mpr (fun e he => ?_)
  have hE : MeasurableSet (e ∩ sᶜ) := he.inter hsm.compl
  have hS : μ (e ∩ s) = 0 := measure_mono_null inter_subset_right hμ
  have hC : ν (e ∩ sᶜ) = 0 := measure_mono_null inter_subset_right hν
  have heq : μ (e ∩ sᶜ) + τ (e ∩ sᶜ) = ρ (e ∩ sᶜ) := by
    have hh := congrArg (fun m : Measure α => m (e ∩ sᶜ)) h
    simpa [Measure.add_apply,hC] using hh
  have hμe : μ e = μ (e ∩ sᶜ) := by
    calc
      μ e = μ ((e ∩ s) ∪ (e ∩ sᶜ)) := congrArg μ (inter_union_compl e s).symm
      _ = μ (e ∩ sᶜ) := by
        rw [measure_union (disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)) hE, hS, zero_add]
  rw [hμe]
  calc
    μ (e ∩ sᶜ) ≤ μ (e ∩ sᶜ) + τ (e ∩ sᶜ) := le_self_add
    _ = ρ (e ∩ sᶜ) := heq
    _ ≤ ρ e := measure_mono inter_subset_left

theorem solution {α : Type} [MeasurableSpace α] (μ ν ρ τ : Measure α)
    (h : μ + τ = ρ + ν) (h1 : μ ⟂ₘ ν) (h2 : ρ ⟂ₘ τ) :
    μ = ρ ∧ ν = τ := by
  refine ⟨le_antisymm (component_le h h1) (component_le h.symm h2),?_⟩
  have h' : ν + ρ = τ + μ := by simpa only [add_comm] using h.symm
  exact le_antisymm (component_le h' h1.symm) (component_le h'.symm h2.symm)
