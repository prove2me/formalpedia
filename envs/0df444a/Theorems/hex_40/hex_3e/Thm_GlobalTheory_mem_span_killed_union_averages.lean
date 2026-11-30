-- Prove2me | Theorems.hex_40.hex_3e.Thm_GlobalTheory_mem_span_killed_union_averages
-- name    : GlobalTheory.mem_span_killed_union_averages
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:27.843361+00:00
-- url     : https://prove2.me/theorems/403e2dfa-56cf-4d50-bc4a-cd55148997ea
-- title:
--   Global Theory: mem span killed union averages
-- statement:
--   The Global Theory construction uses the mem span killed union averages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanKilledUnionAverages.lean#L35-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemSpanKilledUnionAverages.lean#L35-L75

import Mathlib
import Definitions.hex_83.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanKilledUnionAverages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.mem_span_killed_union_averages {G M : Type} [Group G] [Fintype G] [AddCommGroup M]
    [Module ℂ M] (S : Submodule ℂ M) (π : G → Module.End ℂ M)
    (hS : ∀ g, ∀ v ∈ S, π g v ∈ S) (h1 : ∀ v ∈ S, π 1 v = v)
    (hmul : ∀ g h, ∀ v ∈ S, π (g * h) v = π h (π g v))
    (C : Set (G → ℂ)) (hC : ∀ c ∈ C, ∀ x : G, (fun g => c (x * g * x⁻¹)) ∈ C)
    (v : M) (hv : v ∈ S) :
    v ∈ Submodule.span ℂ ({w | w ∈ S ∧ ∀ c ∈ C, ∑ g, c g • π g w = 0} ∪
      {u | ∃ c ∈ C, ∃ w ∈ S, u = ∑ g, c g • π g w}) := by sorry
