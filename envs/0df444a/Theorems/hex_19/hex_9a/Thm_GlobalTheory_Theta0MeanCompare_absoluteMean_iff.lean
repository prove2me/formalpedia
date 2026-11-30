-- Prove2me | Theorems.hex_19.hex_9a.Thm_GlobalTheory_Theta0MeanCompare_absoluteMean_iff
-- name    : GlobalTheory.Theta0MeanCompare.absoluteMean_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:57:58.757218+00:00
-- url     : https://prove2.me/theorems/199ad9f1-da94-50fb-a896-5f645ba8c523
-- title:
--   Theta0 Mean Compare: absolute Mean iff
-- statement:
--   The Theta0 Mean Compare construction uses the absolute Mean iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExplicitPosMeanOfPositivePart.lean#L73-L92

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_ad.hex_08.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AbsoluteLogMeanBounds
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitPosMeanOfPositivePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Theta0MeanCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke

theorem GlobalTheory.Theta0MeanCompare.absoluteMean_iff :
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.MeanLeC C D) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ D : D7, SignedLogMeans.PosMeanLeC C D) ↔ AbsoluteLogMeanBounds.AbsoluteMean := by sorry
