-- Prove2me | Theorems.hex_11.hex_24.Thm_GlobalTheory_T_haar_measure_product_groups
-- name    : GlobalTheory.T.haar_measure_product_groups
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:25:23.476685+00:00
-- url     : https://prove2.me/theorems/112423b8-cf3f-4296-8183-eff85b9c6f4c
-- title:
--   T: haar measure product groups
-- statement:
--   The T construction uses the haar measure product groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureProductGroupsStatement.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarMeasureProductGroupsStatement.lean#L6-L16

import Mathlib
import Definitions.hex_c6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroups
import Mathlib
import Definitions.hex_3b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroupsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_measure_product_groups : ∀ (N A B : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
    [SecondCountableTopology N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A]
    [SecondCountableTopology A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [LocallyCompactSpace B]
    [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
    (Ψ : A × B ≃ₜ N) (ω : A → A → B), Continuous (fun p : A × A => ω p.1 p.2) →
    (∀ a b a' b', Ψ (a, b) * Ψ (a', b') = Ψ (a + a', b + b' + ω a a')) →
    ∀ (φ : N ≃ₜ* N) (L₁ : A ≃ₜ+ A) (L₂ : B ≃ₜ+ B), (∀ a b, φ (Ψ (a, b)) = Ψ (L₁ a, L₂ b)) →
      mulEquivHaarChar φ = addEquivAddHaarChar L₁ * addEquivAddHaarChar L₂ := by sorry
