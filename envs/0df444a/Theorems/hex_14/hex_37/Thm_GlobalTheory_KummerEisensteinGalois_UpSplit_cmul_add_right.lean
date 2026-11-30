-- Prove2me | Theorems.hex_14.hex_37.Thm_GlobalTheory_KummerEisensteinGalois_UpSplit_cmul_add_right
-- name    : GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_add_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:43.462617+00:00
-- url     : https://prove2.me/theorems/143791aa-5543-4a58-8d3d-6bdb50edd288
-- title:
--   Up Split: cmul add right
-- statement:
--   The Up Split construction uses the cmul add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EePosFalseDvd.lean#L18-L19

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_5d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EePosFalseDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.UpSplit
open GlobalTheory.KummerEisensteinGalois
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.UpSplit.cmul_add_right (f g h : ℕ → K) (n : ℕ) : cmul f (g + h) n = cmul f g n + cmul f h n := by sorry
