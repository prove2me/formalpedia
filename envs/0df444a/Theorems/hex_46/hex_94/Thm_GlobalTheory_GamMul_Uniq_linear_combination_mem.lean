-- Prove2me | Theorems.hex_46.hex_94.Thm_GlobalTheory_GamMul_Uniq_linear_combination_mem
-- name    : GlobalTheory.GamMul.Uniq.linear_combination_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:49:44.055922+00:00
-- url     : https://prove2.me/theorems/469407bd-8164-52a7-8f96-11a47b6947d0
-- title:
--   Uniq: linear combination mem
-- statement:
--   The Uniq construction uses the linear combination mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L152-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L152-L167

import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_05.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.Uniq
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.GamMul.Uniq.linear_combination_mem {N B : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    {F F' : G → ℂ} (hF : F ∈ T) (hF' : F' ∈ T) (c c' : ℂ) :
    (fun g => c * F g + c' * F' g) ∈ T := by sorry
