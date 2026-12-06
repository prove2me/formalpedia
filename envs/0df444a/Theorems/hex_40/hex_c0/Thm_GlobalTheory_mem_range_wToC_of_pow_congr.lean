-- Prove2me | Theorems.hex_40.hex_c0.Thm_GlobalTheory_mem_range_wToC_of_pow_congr
-- name    : GlobalTheory.mem_range_wToC_of_pow_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:50:55.757754+00:00
-- url     : https://prove2.me/theorems/40c053b2-9fae-50d5-8367-0fcfcad9e353
-- title:
--   Global Theory: mem range w To C of pow congr
-- statement:
--   The Global Theory construction uses the mem range w To C of pow congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L105-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemRangeWittAlgClosureOfBoundedRingHom.lean#L105-L138

import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_f4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRangeWittAlgClosureOfBoundedRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open GlobalTheory

theorem GlobalTheory.mem_range_wToC_of_pow_congr : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (W : Type) [CommRing W], 0 < n →
    (∀ x : W, (p : W) ∣ x ^ (p ^ n) - x) → IsAdicComplete (Ideal.span {(p : W)}) W →
    ∀ φ : W →+* ℂ_[p], (∀ x, ‖φ x‖ ≤ 1) → ∀ x, φ x ∈ Set.range (Formalism.L2.G.Pend.wToC p) := by sorry
