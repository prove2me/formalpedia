-- Prove2me | solution 1 for Erdos910.Rudin.RudinContinuum.stage_inv
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:35:06.216356+00:00
-- url     : https://prove2.me/submissions/aa76b0d5-f2bd-4466-ab19-8142c444875b

import Mathlib
import Definitions.hex_1d.hex_9a.Def_Rudin_Construction
import Theorems.hex_bc.hex_59.Thm_Erdos910_Rudin_RudinContinuum_inv_init
import Theorems.hex_13.hex_78.Thm_Erdos910_Rudin_RudinContinuum_exists_good

section
open Set Metric Topology

namespace Erdos910.Rudin

variable {E : Type} [MetricSpace E]

section Comp

variable {K : Set E}

end Comp

namespace RudinContinuum

variable (R : RudinContinuum E)

theorem Mono.refl (s : St E) : Mono s s := ⟨subset_rfl, subset_rfl, subset_rfl⟩

variable {R}

end RudinContinuum

end Erdos910.Rudin
end

section
open Set Metric Topology Cardinal Ordinal Order

namespace Erdos910.Rudin

section Card

variable {X : Type} [MetricSpace X] [TopologicalSpace.SeparableSpace X]

end Card

namespace RudinContinuum

variable {E : Type} [MetricSpace E] (R : RudinContinuum E)

theorem countable_Iio {β : Ordinal.{0}} (h : β < ω₁) : (Iio β).Countable := by
  rw [← le_aleph0_iff_set_countable, Cardinal.mk_Iio_ordinal, ← lift_aleph0.{1, 0}, Cardinal.lift_le]
  rw [← ord_aleph] at h
  exact lt_aleph_one_iff.1 (lt_ord.1 h)

variable {R}

theorem step_spec {s : St E} (hs : R.Inv s) (t : R.Tgt) :
    R.Inv (step t s) ∧ Mono s (step t s) ∧ R.Handled t s (step t s) := by
  rw [step, dif_pos (exists_good hs t)]
  exact Classical.choose_spec (exists_good hs t)

variable (R)

variable {R} (g : Ordinal.{0} → R.Tgt)

theorem stage_zero : R.stage g 0 = R.init := by simp [stage]

theorem stage_add_one (α : Ordinal.{0}) : R.stage g (α + 1) = step (g α) (R.stage g α) := by
  simp [stage]

theorem stage_limit {β : Ordinal.{0}} (hβ : IsSuccLimit β) :
    R.stage g β = ⟨⋃ α, ⋃ _ : α < β, (R.stage g α).A, ⋃ α, ⋃ _ : α < β, (R.stage g α).Z,
      ⋃ α, ⋃ _ : α < β, (R.stage g α).𝒦⟩ := by
  rw [stage, limitRecOn_limit _ _ _ _ hβ]
  rfl

variable (R)

variable {R}

variable {g}

end RudinContinuum

end Erdos910.Rudin
end

open Set Metric Topology Cardinal Ordinal Order
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.RudinContinuum
variable {E : Type} [MetricSpace E] (R : RudinContinuum E)
variable {R}
variable (R)
variable {R} (g : Ordinal.{0} → R.Tgt)
theorem solution : ∀ β < ω₁, R.Inv (R.stage g β) ∧ ∀ α ≤ β, Mono (R.stage g α) (R.stage g β) := by
  intro β
  induction β using Ordinal.induction with
  | h β ih =>
  intro hβ
  rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, rfl⟩ | hlim
  · refine ⟨by rw [stage_zero]; exact R.inv_init, fun α hα => ?_⟩
    rw [nonpos_iff_eq_zero.1 hα]
    exact Mono.refl _
  · rw [Order.succ_eq_add_one] at hβ ih ⊢
    have hγ : γ < γ + 1 := lt_add_one γ
    obtain ⟨hinv, hmono⟩ := ih γ hγ (hγ.trans hβ)
    obtain ⟨hinv', hmono', -⟩ := step_spec hinv (g γ)
    rw [stage_add_one]
    refine ⟨hinv', fun α hα => ?_⟩
    rcases hα.lt_or_eq with hα | rfl
    · exact (hmono α (Order.lt_add_one_iff.1 hα)).trans hmono'
    · rw [stage_add_one]; exact Mono.refl _
  · have hpos : 0 < β := hlim.bot_lt
    have IH : ∀ α < β, R.Inv (R.stage g α) := fun α h => (ih α h (h.trans hβ)).1
    have MO : ∀ α < β, ∀ α' ≤ α, Mono (R.stage g α') (R.stage g α) :=
      fun α h => (ih α h (h.trans hβ)).2
    have hcI : (Iio β).Countable := countable_Iio hβ
    have hcount : ∀ f : Ordinal.{0} → Set E, (∀ α < β, (f α).Countable) →
        (⋃ α, ⋃ _ : α < β, f α).Countable := by
      intro f hf
      have : (⋃ α, ⋃ _ : α < β, f α) = ⋃ α ∈ Iio β, f α := rfl
      rw [this]
      exact hcI.biUnion fun α h => hf α h
    have hcount' : ∀ f : Ordinal.{0} → Set (Set E), (∀ α < β, (f α).Countable) →
        (⋃ α, ⋃ _ : α < β, f α).Countable := by
      intro f hf
      have : (⋃ α, ⋃ _ : α < β, f α) = ⋃ α ∈ Iio β, f α := rfl
      rw [this]
      exact hcI.biUnion fun α h => hf α h
    rw [stage_limit g hlim]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun α hα => ?_⟩
    · exact iUnion₂_subset fun α h => (IH α h).sub
    · rw [disjoint_left]
      intro x hxA hxZ
      obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hxA
      obtain ⟨δ, hδ, hxδ⟩ := mem_iUnion₂.1 hxZ
      have hμ : max γ δ < β := max_lt hγ hδ
      exact disjoint_left.1 (IH _ hμ).h1 ((MO _ hμ γ (le_max_left _ _)).A hxγ)
        ((MO _ hμ δ (le_max_right _ _)).Z hxδ)
    · intro p hp
      obtain ⟨γ, hγ, hpγ⟩ := mem_iUnion₂.1 hp
      exact ((IH γ hγ).h2 p hpγ).trans (subset_iUnion₂_of_subset γ hγ subset_rfl)
    · exact hcount _ fun α h => (IH α h).h3
    · exact hcount' _ fun α h => (IH α h).h4c
    · intro x hx
      obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.1 hx
      obtain ⟨K, hK, hxK⟩ := (IH γ hγ).h4 hxγ
      exact ⟨K, mem_iUnion₂.2 ⟨γ, hγ, hK⟩, hxK⟩
    · exact (IH 0 hpos).bad.trans (subset_iUnion₂_of_subset 0 hpos subset_rfl)
    · intro S hS K hK
      obtain ⟨γ, hγ, hKγ⟩ := mem_iUnion₂.1 hK
      rcases (IH γ hγ).h5 S hS K hKγ with h | h
      · exact Or.inl (h.mono (inter_subset_inter_right _
          (subset_iUnion₂_of_subset γ hγ subset_rfl)))
      · exact Or.inr h
    · rcases hα.lt_or_eq with hα | rfl
      · exact ⟨subset_iUnion₂_of_subset α hα subset_rfl,
          subset_iUnion₂_of_subset α hα subset_rfl, subset_iUnion₂_of_subset α hα subset_rfl⟩
      · rw [stage_limit g hlim]; exact Mono.refl _
