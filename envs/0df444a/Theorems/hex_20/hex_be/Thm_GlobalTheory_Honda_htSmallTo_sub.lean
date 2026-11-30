-- Prove2me | Theorems.hex_20.hex_be.Thm_GlobalTheory_Honda_htSmallTo_sub
-- name    : GlobalTheory.Honda.htSmallTo_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:42:38.46193+00:00
-- url     : https://prove2.me/theorems/20be7ad0-44e1-55ce-8cbe-36446a7ac24d
-- title:
--   Honda: ht Small To sub
-- statement:
--   The Honda construction uses the ht Small To sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MultiplicationSeriesUnitCoeffNormLe.lean#L88-L92

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0b.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda
open PowerSeries
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.Honda.htSmallTo_sub {f g : K⟦X⟧} (hf : HtSmallTo 0 f) (hg : HtSmallTo 0 g) : HtSmallTo 0 (f - g) := by sorry
