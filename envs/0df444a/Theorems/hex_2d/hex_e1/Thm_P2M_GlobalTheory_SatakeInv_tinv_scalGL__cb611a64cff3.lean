-- Prove2me | Theorems.hex_2d.hex_e1.Thm_P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3
-- name    : P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T12:56:30.382159+00:00
-- url     : https://prove2.me/theorems/2de1a77f-70d1-5627-b1bf-5599ebad9e2f
-- title:
--   P2 M Global Theory Satake Inv tinv scal GL  cb611a64cff3: P2 M Global Theory Satake Inv tinv scal GL  cb611a64cff3
-- statement:
--   The P2 M Global Theory Satake Inv tinv scal GL  cb611a64cff3 construction uses the P2 M Global Theory Satake Inv tinv scal GL  cb611a64cff3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L47-L49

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

theorem P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3 (c : Kˣ) : tinv (scalGL c : GL (Fin r) K) = (scalGL c)⁻¹ := by sorry

alias «GlobalTheory».«SatakeInv».«tinv_scalGL'» := P2M_GlobalTheory_SatakeInv_tinv_scalGL__cb611a64cff3
