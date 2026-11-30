-- Prove2me | Theorems.hex_1e.hex_e6.Thm_GlobalTheory_LocInField_le_locAt
-- name    : GlobalTheory.LocInField.le_locAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:07:24.791893+00:00
-- url     : https://prove2.me/theorems/1ee61464-a6d2-5a7f-918a-a1f075e7a801
-- title:
--   Loc In Field: le loc At
-- statement:
--   The Loc In Field construction uses the le loc At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalSubringMonicRootsResidue.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalSubringMonicRootsResidue.lean#L29-L30

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalSubringMonicRootsResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.LocInField
variable {K : Type} [Field K]

theorem GlobalTheory.LocInField.le_locAt (R : Subring K) (𝔪 : Ideal R) [𝔪.IsPrime] : R ≤ locAt R 𝔪 := by sorry
