-- Prove2me | Theorems.hex_3d.hex_86.Thm_GlobalTheory_T_exists_holomorphic_root_upperHalfPlane_of_order_dvd
-- name    : GlobalTheory.T.exists_holomorphic_root_upperHalfPlane_of_order_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:35.638851+00:00
-- url     : https://prove2.me/theorems/3d8698d3-e7f0-5922-b22d-93fac77365d7
-- title:
--   T: exists holomorphic root upper Half Plane of order dvd
-- statement:
--   The T construction uses the exists holomorphic root upper Half Plane of order dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvd
import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.KZ
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_holomorphic_root_upperHalfPlane_of_order_dvd : ∀ (h : ℂ → ℂ) (m : ℕ), 0 < m → DifferentiableOn ℂ h Hs → (∀ τ ∈ Hs, ∀ k : ℤ, meromorphicOrderAt h τ = (k : WithTop ℤ) → (m : ℤ) ∣ k) → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Hs ∧ ∀ z ∈ Hs, g z ^ m = h z := by sorry
