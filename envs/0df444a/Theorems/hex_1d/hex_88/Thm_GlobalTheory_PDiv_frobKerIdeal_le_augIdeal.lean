-- Prove2me | Theorems.hex_1d.hex_88.Thm_GlobalTheory_PDiv_frobKerIdeal_le_augIdeal
-- name    : GlobalTheory.PDiv.frobKerIdeal_le_augIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T22:36:12.795614+00:00
-- url     : https://prove2.me/theorems/1d8800f5-737f-54d4-beb2-ee3101f42381
-- title:
--   PDiv: frob Ker Ideal le aug Ideal
-- statement:
--   The PDiv construction uses the frob Ker Ideal le aug Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobKerIdealLeAugIdeal.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobKerIdealLeAugIdeal.lean#L20-L22

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra Bialgebra
open GlobalTheory GlobalTheory.PDiv

theorem GlobalTheory.PDiv.frobKerIdeal_le_augIdeal {p : ℕ} (hp : p ≠ 0) (R H : Type) [CommRing R] [CommRing H]
    [Bialgebra R H] : frobKerIdeal p R H ≤ augIdeal R H := by sorry
