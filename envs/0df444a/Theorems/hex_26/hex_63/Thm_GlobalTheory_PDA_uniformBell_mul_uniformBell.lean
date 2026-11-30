-- Prove2me | Theorems.hex_26.hex_63.Thm_GlobalTheory_PDA_uniformBell_mul_uniformBell
-- name    : GlobalTheory.PDA.uniformBell_mul_uniformBell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:05:19.344193+00:00
-- url     : https://prove2.me/theorems/26638fdc-94c4-5650-af79-276d9ea5395d
-- title:
--   PDA: uniform Bell mul uniform Bell
-- statement:
--   The PDA construction uses the uniform Bell mul uniform Bell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L92-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPreDividedPowersAugmentationIdeal.lean#L92-L103

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset

theorem GlobalTheory.PDA.uniformBell_mul_uniformBell (m n k : ℕ) (hk : k ≠ 0) :
    m.uniformBell k * n.uniformBell k * (m * k + n * k).choose (m * k) = (m + n).choose m * (m + n).uniformBell k := by sorry
