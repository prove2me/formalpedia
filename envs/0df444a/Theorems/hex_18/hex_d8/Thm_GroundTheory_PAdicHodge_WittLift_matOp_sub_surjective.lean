-- Prove2me | Theorems.hex_18.hex_d8.Thm_GroundTheory_PAdicHodge_WittLift_matOp_sub_surjective
-- name    : GroundTheory.PAdicHodge.WittLift.matOp_sub_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:50.999486+00:00
-- url     : https://prove2.me/theorems/18d8cdfb-23c1-4048-ad17-329397b30a6c
-- title:
--   Witt Lift: mat Op sub surjective
-- statement:
--   The Witt Lift construction uses the mat Op sub surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L199-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L199-L209

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [Field k] [IsAlgClosed k] [CharP k p] {ι : Type*} [Fintype ι] {e : ℕ}

theorem GroundTheory.PAdicHodge.WittLift.matOp_sub_surjective (he : 0 < e) (A : Matrix ι ι (𝕎 k)) {τ : 𝕎 k →+* 𝕎 k}
    (hτ : ∀ y, (τ y).coeff 0 = y.coeff 0 ^ p ^ e) (z : ι → 𝕎 k) :
    ∃ x, matOp A τ x - x = z := by sorry
