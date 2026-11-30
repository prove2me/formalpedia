-- Prove2me | Theorems.hex_2f.hex_8b.Thm_GlobalTheory_T_exists_nhds_fix_of_continuous_coefficients
-- name    : GlobalTheory.T.exists_nhds_fix_of_continuous_coefficients
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T12:30:20.458903+00:00
-- url     : https://prove2.me/theorems/2f8ba925-739d-4f48-89fb-1861e341f6d3
-- title:
--   T: exists nhds fix of continuous coefficients
-- statement:
--   The T construction uses the exists nhds fix of continuous coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdsFixOfContinuousCoefficientsStatement.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdsFixOfContinuousCoefficientsStatement.lean#L7-L15

import Mathlib
import Definitions.hex_fd.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsFixOfContinuousCoefficients
import Mathlib
import Definitions.hex_e2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsFixOfContinuousCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_nhds_fix_of_continuous_coefficients : (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (s : Set V),
    (∀ l : V →ₗ[ℂ] ℂ, ∃ C : ℝ, ∀ x ∈ s, ‖l x‖ ≤ C) → FiniteDimensional ℂ (Submodule.span ℂ s)) →
  ∀ {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V]
    (S : G → Module.End ℂ V), (∀ x ∈ H, ∀ y ∈ H, S (x * y) = S x * S y) → S 1 = 1 →
    (∀ (l : V →ₗ[ℂ] ℂ) (w : V), ContinuousOn (fun x => l (S x w)) (H : Set G)) →
    (∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, K ≤ H ∧ IsCompact (K : Set G) ∧
      (∃ O : Set G, IsOpen O ∧ (1 : G) ∈ O ∧ ∀ x ∈ O, x ∈ H → x ∈ K) ∧ (K : Set G) ⊆ U) →
    ∀ v : V, ∃ U ∈ 𝓝 (1 : G), ∀ x ∈ U, x ∈ H → S x v = v := by sorry
