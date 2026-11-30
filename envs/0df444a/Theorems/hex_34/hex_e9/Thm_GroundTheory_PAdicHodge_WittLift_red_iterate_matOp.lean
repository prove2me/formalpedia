-- Prove2me | Theorems.hex_34.hex_e9.Thm_GroundTheory_PAdicHodge_WittLift_red_iterate_matOp
-- name    : GroundTheory.PAdicHodge.WittLift.red_iterate_matOp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:10:33.675172+00:00
-- url     : https://prove2.me/theorems/34e99a03-ff17-5464-b741-f39e0d7058d1
-- title:
--   Witt Lift: red iterate mat Op
-- statement:
--   The Witt Lift construction uses the red iterate mat Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L160-L165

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
variable [CommRing k] [CharP k p] {ι : Type*} [Fintype ι]
variable {e : ℕ}

theorem GroundTheory.PAdicHodge.WittLift.red_iterate_matOp (A : Matrix ι ι (𝕎 k)) {τ : 𝕎 k →+* 𝕎 k}
    (hτ : ∀ y, (τ y).coeff 0 = y.coeff 0 ^ p ^ e) (x : ι → 𝕎 k) (N : ℕ) :
    red ((⇑(matOp A τ))^[N] x) = (⇑(resOp A e))^[N] (red x) := by sorry
