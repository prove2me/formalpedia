-- Prove2me | Theorems.hex_2d.hex_c2.Thm_GlobalTheory_FGDepth_det_eq_det_minor_of_unit_rows
-- name    : GlobalTheory.FGDepth.det_eq_det_minor_of_unit_rows
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:38:20.148996+00:00
-- url     : https://prove2.me/theorems/2dc264eb-95a1-44fb-87b0-011f478f0af3
-- title:
--   FGDepth: det eq det minor of unit rows
-- statement:
--   The FGDepth construction uses the det eq det minor of unit rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTypicalCurveBasisAdaptedToSaturatedFrame.lean#L12-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTypicalCurveBasisAdaptedToSaturatedFrame.lean#L12-L39

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_55.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTypicalCurveBasisAdaptedToSaturatedFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth

theorem GlobalTheory.FGDepth.det_eq_det_minor_of_unit_rows {K : Type} [CommRing K] {i d : ℕ} (r : Fin i → Fin d)
    (hr : Function.Injective r) (M : Matrix (Fin d) (Fin d) K)
    (hM : ∀ e, e ∉ Set.range r → ∀ c, M e c = if c = e then 1 else 0) :
    M.det = (M.submatrix r r).det := by sorry
