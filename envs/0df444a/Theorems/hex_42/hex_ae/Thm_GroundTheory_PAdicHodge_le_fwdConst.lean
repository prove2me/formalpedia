-- Prove2me | Theorems.hex_42.hex_ae.Thm_GroundTheory_PAdicHodge_le_fwdConst
-- name    : GroundTheory.PAdicHodge.le_fwdConst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:47:37.941969+00:00
-- url     : https://prove2.me/theorems/42ae936d-f676-4009-b704-1952f14c128a
-- title:
--   PAdic Hodge: le fwd Const
-- statement:
--   The PAdic Hodge construction uses the le fwd Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMApprox.lean#L45-L47

import Mathlib
import Definitions.hex_5c.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaDMForward
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology

theorem GroundTheory.PAdicHodge.le_fwdConst {q : ℕ} (hq : 2 ≤ q) (c : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (k : ℕ) :
    ρ ^ (-((c * k : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ (q ^ k - 1) ≤ fwdConst q c ρ := by sorry
