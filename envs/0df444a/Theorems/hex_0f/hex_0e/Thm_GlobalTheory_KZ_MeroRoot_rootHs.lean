-- Prove2me | Theorems.hex_0f.hex_0e.Thm_GlobalTheory_KZ_MeroRoot_rootHs
-- name    : GlobalTheory.KZ.MeroRoot.rootHs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:40.571797+00:00
-- url     : https://prove2.me/theorems/0f0e49ee-d2a8-4aa4-ad0b-f867a4208f37
-- title:
--   Mero Root: root Hs
-- statement:
--   The Mero Root construction uses the root Hs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMeromorphicRootOfMemModularFunctionTowerUn.lean#L20-L22

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceOverJLineOfUpperHalfPlanePointStatement
import Definitions.hex_57.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AnMeromorphicAtUpperHalfPlaneStatement
import Definitions.hex_18.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlaneOfOrderDvdStatement
import Definitions.hex_65.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUn
import Theorems.hex_91.hex_08.Thm_GlobalTheory_RootHs_rootHs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.MeroRoot

theorem GlobalTheory.KZ.MeroRoot.rootHs (h : ℂ → ℂ) (m : ℕ) (hm : 0 < m) (hh : DifferentiableOn ℂ h Hs)
    (hdiv : ∀ τ ∈ Hs, ∀ k : ℤ, meromorphicOrderAt h τ = (k : WithTop ℤ) → (m : ℤ) ∣ k) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Hs ∧ ∀ z ∈ Hs, g z ^ m = h z := by sorry
