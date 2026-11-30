-- Prove2me | Theorems.hex_2c.hex_4c.Thm_GlobalTheory_CyclotomicQExpansion_cm_one
-- name    : GlobalTheory.CyclotomicQExpansion.cm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:38:27.378799+00:00
-- url     : https://prove2.me/theorems/2c4cafc9-1640-5718-a4f6-234419912611
-- title:
--   Cyclotomic QExpansion: cm one
-- statement:
--   The Cyclotomic QExpansion construction uses the cm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean#L77-L82

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
open GlobalTheory GlobalTheory.CyclotomicQExpansion
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CyclotomicQExpansion.cm_one (c : ℚ → R) (hc : c 0 = 1) : cm c (1 : HahnSeries ℚ R) = 1 := by sorry
