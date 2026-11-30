-- Prove2me | solution 1 for nhdsGT_subtype_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:16:42.358933+00:00
-- url     : https://prove2.me/submissions/63d54ffe-072a-4faa-974e-1f80dfbf7c5d

import Mathlib

open Filter Set TopologicalSpace
open scoped ENNReal Topology

variable {ι Ω E : Type*}

variable [LinearOrder ι] [PseudoEMetricSpace E]

variable [TopologicalSpace ι]

section Separable

end Separable

set_option autoImplicit false


theorem solution {s : Set ι} {x : ι} (hx : x ∈ s) :
    𝓝[>] (⟨x, hx⟩ : s) = ⊥ ↔ 𝓝[s ∩ Ioi x] x = ⊥ := by
  have hI : (Set.Ioi (⟨x, hx⟩ : s)) = Subtype.val ⁻¹' (Set.Ioi x) := rfl
  rw [hI, nhdsWithin_subtype_eq_bot_iff, nhdsWithin_inter]
  simp [nhdsWithin, inf_comm, inf_left_comm, inf_assoc]

