-- Prove2me | Theorems.hex_41.hex_04.Thm_GlobalTheory_SatakeInv_tinv_injective
-- name    : GlobalTheory.SatakeInv.tinv_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:45:00.362891+00:00
-- url     : https://prove2.me/theorems/4104974d-569a-56f0-b2b2-e0cff46d94c3
-- title:
--   Satake Inv: tinv injective
-- statement:
--   The Satake Inv construction uses the tinv injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L51-L52

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem GlobalTheory.SatakeInv.tinv_injective : Function.Injective (tinv : GL (Fin r) K → GL (Fin r) K) := by sorry
