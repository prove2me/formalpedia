-- Prove2me | Theorems.hex_30.hex_7c.Thm_GlobalTheory_Cong_OpPoly_opOf_conv
-- name    : GlobalTheory.Cong.OpPoly.opOf_conv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:53:02.882806+00:00
-- url     : https://prove2.me/theorems/307ce8e2-666f-4924-8e7b-05e3cb0f5236
-- title:
--   Op Poly: op Of conv
-- statement:
--   The Op Poly construction uses the op Of conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OpOfAevalExists.lean#L30-L33

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_9c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OpOfAevalExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
noncomputable section
open GlobalTheory GlobalTheory.Cong GlobalTheory.Cong.OpPoly
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

theorem GlobalTheory.Cong.OpPoly.opOf_conv (F f : G →₀ ℂ) (v : V) : opOf ρ (conv F f) v = opOf ρ F (opOf ρ f v) := by sorry
