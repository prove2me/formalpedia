-- Prove2me | Theorems.hex_38.hex_e2.Thm_GlobalTheory_PicDiv_coeff_one_hasse
-- name    : GlobalTheory.PicDiv.coeff_one_hasse
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:09:40.023962+00:00
-- url     : https://prove2.me/theorems/38e2acf4-a080-5bdb-9f87-fb80866d1dc0
-- title:
--   Pic Div: coeff one hasse
-- statement:
--   The Pic Div construction uses the coeff one hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffHasse.lean#L20-L22

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]

theorem GlobalTheory.PicDiv.coeff_one_hasse (l : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff 1 (hasse l φ) = ((l + 1 : ℕ) : R) * PowerSeries.coeff (l + 1) φ := by sorry
