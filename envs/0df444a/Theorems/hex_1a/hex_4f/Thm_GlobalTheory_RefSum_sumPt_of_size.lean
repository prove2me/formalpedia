-- Prove2me | Theorems.hex_1a.hex_4f.Thm_GlobalTheory_RefSum_sumPt_of_size
-- name    : GlobalTheory.RefSum.sumPt_of_size
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:46:53.15596+00:00
-- url     : https://prove2.me/theorems/1a4fa969-8798-5bb9-9476-afe448063bf8
-- title:
--   Ref Sum: sum Pt of size
-- statement:
--   The Ref Sum construction uses the sum Pt of size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfSize.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPointOfSize.lean#L10-L10

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfWeightNumericalStatement
import Definitions.hex_4f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumericalPointOfSizeStatement
import Definitions.hex_88.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPointOfSizeStatement
import Definitions.hex_46.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPointOfSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RefSum GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.RefSum

theorem GlobalTheory.RefSum.sumPt_of_size : Size → SumPt := by sorry
