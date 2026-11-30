-- Prove2me | Theorems.hex_46.hex_8c.Thm_GlobalTheory_LKMid_t2Space_kq
-- name    : GlobalTheory.LKMid.t2Space_kq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:26.968187+00:00
-- url     : https://prove2.me/theorems/468ced74-571e-507d-9433-6b6985c02e79
-- title:
--   LKMid: t2 Space kq
-- statement:
--   The LKMid construction uses the t2 Space kq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceKq.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceKq.lean#L10-L20

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_82.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceKq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LKMid GlobalTheory.LKTrip GlobalTheory.LKRes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.t2Space_kq {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) :
    T2Space (KQ p K r) := by sorry
