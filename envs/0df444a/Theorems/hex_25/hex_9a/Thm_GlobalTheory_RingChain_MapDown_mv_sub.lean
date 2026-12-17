-- Prove2me | Theorems.hex_25.hex_9a.Thm_GlobalTheory_RingChain_MapDown_mv_sub
-- name    : GlobalTheory.RingChain.MapDown.mv_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:01:27.270054+00:00
-- url     : https://prove2.me/theorems/259a7a8a-3abe-5985-8d69-ab7a57b51dfb
-- title:
--   Map Down: mv sub
-- statement:
--   The Map Down construction uses the mv sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemBaseOf.lean#L28-L30

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_77.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBaseOf
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.MapDown
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {h : ℕ}

theorem GlobalTheory.RingChain.MapDown.mv_sub (φ : A →+* B) (M : Matrix (Fin h) (Fin h) ℤ) (x y : Fin h → A) :
    mv φ M (x - y) = mv φ M x - mv φ M y := by sorry
