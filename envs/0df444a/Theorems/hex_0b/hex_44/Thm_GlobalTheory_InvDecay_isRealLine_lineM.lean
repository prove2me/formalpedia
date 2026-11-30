-- Prove2me | Theorems.hex_0b.hex_44.Thm_GlobalTheory_InvDecay_isRealLine_lineM
-- name    : GlobalTheory.InvDecay.isRealLine_lineM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:52.47161+00:00
-- url     : https://prove2.me/theorems/0b443925-bda8-576b-9354-ea7605aaf6d2
-- title:
--   Inv Decay: is Real Line line M
-- statement:
--   The Inv Decay construction uses the is Real Line line M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L108-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InverseAdelicThetaTransformRapidDecay.lean#L108-L125

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvDecay.isRealLine_lineM {N : ℕ} (l : Fin N) (w₀ : {w : InfinitePlace F // w.IsReal}) :
    IsRealLine (lineM (F := F) l w₀) := by sorry
