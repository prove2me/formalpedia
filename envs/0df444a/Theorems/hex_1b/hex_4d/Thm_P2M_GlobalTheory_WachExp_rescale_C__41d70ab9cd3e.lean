-- Prove2me | Theorems.hex_1b.hex_4d.Thm_P2M_GlobalTheory_WachExp_rescale_C__41d70ab9cd3e
-- name    : P2M_GlobalTheory_WachExp_rescale_C__41d70ab9cd3e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:02.666733+00:00
-- url     : https://prove2.me/theorems/1b4d0fd3-c2f3-54a4-b6ed-4b342dec42e4
-- title:
--   P2 M Global Theory Wach Exp rescale C  41d70ab9cd3e: P2 M Global Theory Wach Exp rescale C  41d70ab9cd3e
-- statement:
--   The P2 M Global Theory Wach Exp rescale C  41d70ab9cd3e construction uses the P2 M Global Theory Wach Exp rescale C  41d70ab9cd3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffExpSub.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantCoeffExpSub.lean#L68-L70

import Mathlib
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BoundedOnFramesIffIntegralOnFrames
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
open GlobalTheory GlobalTheory.WachExp
open PowerSeries
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)

theorem P2M_GlobalTheory_WachExp_rescale_C__41d70ab9cd3e (r z : ↥LL.1) : rescale r (C z) = C z := by sorry

alias «GlobalTheory».«WachExp».«rescale_C'» := P2M_GlobalTheory_WachExp_rescale_C__41d70ab9cd3e
