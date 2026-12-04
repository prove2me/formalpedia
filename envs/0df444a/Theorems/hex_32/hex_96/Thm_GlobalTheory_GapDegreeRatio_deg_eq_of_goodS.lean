-- Prove2me | Theorems.hex_32.hex_96.Thm_GlobalTheory_GapDegreeRatio_deg_eq_of_goodS
-- name    : GlobalTheory.GapDegreeRatio.deg_eq_of_goodS
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:10:28.42648+00:00
-- url     : https://prove2.me/theorems/3296e052-38c2-5720-9bea-4ebaa3381a54
-- title:
--   Gap Degree Ratio: deg eq of good S
-- statement:
--   The Gap Degree Ratio construction uses the deg eq of good S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeRatioEqHarishChandraRatioLargeGap.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FormalDegreeRatioEqHarishChandraRatioLargeGap.lean#L14-L55

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdDiffEqProdFactorial
import Definitions.hex_61.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeRatioEqHarishChandraRatioLargeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.GapDegreeRatio

theorem GlobalTheory.GapDegreeRatio.deg_eq_of_goodS (hH : GlobalTheory.GapIn.Hyp) (D : D7) :
    ∃ c : ℝ, 0 < c ∧ ∀ (W : LocW D.R.k D.R.rS) (l : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W) (h : ℝ),
      GoodS D l A → GapAtLeast (epsSH D.R) l h → Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h →
      A.deg = c * Formalism.QuantumDeterminants.fdegHC l := by sorry
