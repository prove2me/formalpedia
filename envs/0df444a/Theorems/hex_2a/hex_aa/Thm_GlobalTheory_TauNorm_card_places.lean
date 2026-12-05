-- Prove2me | Theorems.hex_2a.hex_aa.Thm_GlobalTheory_TauNorm_card_places
-- name    : GlobalTheory.TauNorm.card_places
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:41:28.321817+00:00
-- url     : https://prove2.me/theorems/2aaa818c-3570-5af0-a963-a83415cf4a5d
-- title:
--   Tau Norm: card places
-- statement:
--   The Tau Norm construction uses the card places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightBoundByInfinityNorm.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightBoundByInfinityNorm.lean#L70-L76

import Mathlib
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_16.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzProperties
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightBoundByInfinityNorm
import Theorems.hex_4b.hex_ca.Thm_GlobalTheory_Count_FrameMajorant_card_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.RowLev NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TauNorm

theorem GlobalTheory.TauNorm.card_places (I : AutInst) : Fintype.card (InfinitePlace I.F) = I.f := by sorry
