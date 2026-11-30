-- Prove2me | Theorems.hex_06.hex_00.Thm_GlobalTheory_OrbFinAf_inv_mem_IntV
-- name    : GlobalTheory.OrbFinAf.inv_mem_IntV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:57.974164+00:00
-- url     : https://prove2.me/theorems/060003e8-e37d-5251-9e8e-2634f8966701
-- title:
--   Orb Fin Af: inv mem Int V
-- statement:
--   The Orb Fin Af construction uses the inv mem Int V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvMemIntV.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvMemIntV.lean#L31-L37

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.OrbFinAf
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.OrbFinAf.inv_mem_IntV (G : HTGroup p) (v : AwayP p) {g : Gv G v} (h : g ∈ IntV G v) : g⁻¹ ∈ IntV G v := by sorry
