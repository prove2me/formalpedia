-- Prove2me | Theorems.hex_27.hex_53.Thm_GlobalTheory_DenAway_isOpen_intAfP
-- name    : GlobalTheory.DenAway.isOpen_intAfP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:24:14.642336+00:00
-- url     : https://prove2.me/theorems/2753a122-aa4a-41b2-b497-2f6fa4e8f850
-- title:
--   Den Away: is Open int Af P
-- statement:
--   The Den Away construction uses the is Open int Af P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfOrderPullbackAlongHom.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HopfOrderPullbackAlongHom.lean#L16-L17

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_84.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrderPullbackAlongHom
import Theorems.hex_c9.hex_bf.Thm_GlobalTheory_LKTrip_LevelExists_isOpen_intAfP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.DenAway
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped RestrictedProduct

theorem GlobalTheory.DenAway.isOpen_intAfP (p : ℕ) : IsOpen (intAfP p) := by sorry
