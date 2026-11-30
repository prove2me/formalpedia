-- Prove2me | Theorems.hex_3f.hex_ee.Thm_GlobalTheory_GamMul_Uniq_mult
-- name    : GlobalTheory.GamMul.Uniq.mult
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:49:43.140957+00:00
-- url     : https://prove2.me/theorems/3feecc3c-a684-5f59-bfa3-f7bb502694d6
-- title:
--   Uniq: mult
-- statement:
--   The Uniq construction uses the mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L318-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantIntegralUnipotentCompact.lean#L318-L364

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

theorem GlobalTheory.GamMul.Uniq.mult {N B : Subgroup G} {T : Set (G → ℂ)}
    (hT : ∀ F, F ∈ T ↔ (∀ u ∈ N, ∀ g, F (u * g) = F g) ∧ IsLocallyConstant F ∧
      ∃ C : Set G, IsCompact C ∧ C ⊆ B ∧ ∀ g, F g ≠ 0 → ∃ u ∈ N, ∃ c ∈ C, g = u * c)
    (h2 : ∀ K : Subgroup G, K ≤ B → IsCompact (K : Set G) → IsOpen ((Subtype.val : B → G) ⁻¹' K) →
      IsClopen {g : G | ∃ u ∈ N, ∃ c ∈ K, g = u * c})
    {I : (G → ℂ) → ℂ}
    (hlin : ∀ F ∈ T, ∀ F' ∈ T, ∀ c c' : ℂ, I (fun g => c * F g + c' * F' g) = c * I F + c' * I F')
    (hinv : ∀ F ∈ T, ∀ x ∈ B, I (fun g => F (g * x)) = I F)
    {P Q : Subgroup G} (hPQ : P ≤ Q) (hQB : Q ≤ B) (hPc : IsCompact (P : Set G))
    (hPo : IsOpen ((Subtype.val : B → G) ⁻¹' P)) (hQc : IsCompact (Q : Set G))
    (hQo : IsOpen ((Subtype.val : B → G) ⁻¹' Q))
    (hnorm : ∀ x ∈ Q, ∀ y ∈ P, x * y * x⁻¹ ∈ P) :
    I ((ncos N Q).indicator fun _ => (1 : ℂ)) = 0 ↔ I ((ncos N P).indicator fun _ => (1 : ℂ)) = 0 := by sorry
