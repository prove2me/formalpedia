-- Prove2me | Theorems.hex_23.hex_0f.Thm_GlobalTheory_T_etale_space_covering_map
-- name    : GlobalTheory.T.etale_space_covering_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:25:43.208357+00:00
-- url     : https://prove2.me/theorems/230fc6b3-8fb3-5d2e-a55e-d30c6bb36bc1
-- title:
--   T: etale space covering map
-- statement:
--   The T construction uses the etale space covering map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMapStatement.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMapStatement.lean#L7-L14

import Mathlib
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_space_covering_map : ∀ {X : Type} [TopologicalSpace X] (P : Set X → (X → ℂ) → Prop),
    (∀ O f, P O f → IsOpen O) →
    (∀ O O' f, P O f → IsOpen O' → O' ⊆ O → P O' f) →
    (∀ O f (c : ℂ), P O f → P O (fun y => f y + c)) →
    (∀ x, ∃ O f, x ∈ O ∧ P O f) →
    (∀ O f g, P O f → P O g → IsOpen {y | y ∈ O ∧ f y = g y}) →
    IsCoveringMap (GlobalTheory.PrimLift.Etale.proj P) := by sorry
