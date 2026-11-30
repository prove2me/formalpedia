-- Prove2me | Theorems.hex_0d.hex_ad.Thm_UpperTheory_smoothPt_weightedGradedAlgebra_basePoint
-- name    : UpperTheory.smoothPt_weightedGradedAlgebra_basePoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:41:09.807378+00:00
-- url     : https://prove2.me/theorems/0dada3ab-fd0d-5338-8d67-a1c8ae954c7e
-- title:
--   Upper Theory: smooth Pt weighted Graded Algebra base Point
-- statement:
--   The Upper Theory construction uses the smooth Pt weighted Graded Algebra base Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/SmoothPtWeightedGradedAlgebraBasePoint.lean#L5-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/SmoothPtWeightedGradedAlgebraBasePoint.lean#L5-L29

import Definitions.hex_89.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_MemSatSqIffConstantCoeffAndLinearCoeffEqZero
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_40.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SmoothPtWeightedGradedAlgebraBasePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia.Abs

theorem UpperTheory.smoothPt_weightedGradedAlgebra_basePoint :
    ∀ (O : Type) [CommRing O] [IsDomain O] (σ : Type) [Fintype σ] (wt : σ → ℤ),
        SmoothPt (Fgr O wt) (x0 O wt) (fun j => Nat.card {i // wt i = j}) := by sorry
