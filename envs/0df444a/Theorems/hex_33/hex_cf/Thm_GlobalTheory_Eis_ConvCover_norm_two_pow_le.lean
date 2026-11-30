-- Prove2me | Theorems.hex_33.hex_cf.Thm_GlobalTheory_Eis_ConvCover_norm_two_pow_le
-- name    : GlobalTheory.Eis.ConvCover.norm_two_pow_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:15:19.874134+00:00
-- url     : https://prove2.me/theorems/33cf286b-9b3d-5f73-91d4-f171d0553f11
-- title:
--   Conv Cover: norm two pow le
-- statement:
--   The Conv Cover construction uses the norm two pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdeleCoverModFieldShrunkCompact.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsAdeleCoverModFieldShrunkCompact.lean#L28-L32

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_4b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAdeleCoverModFieldShrunkCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.Eis.Conv
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.ConvCover

theorem GlobalTheory.Eis.ConvCover.norm_two_pow_le {F : Type} [Field F] (w : InfinitePlace F) (m : ℕ) :
    ‖(2 : w.Completion) ^ m‖ ≤ 2 ^ m := by sorry
