-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.algNorm_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:07.31552+00:00
-- url     : https://prove2.me/submissions/d5399e86-cda9-4074-843b-67c1b651b7de

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical
namespace PIW.MinkowskiIdealBound.MinkR
theorem _root_.solution {A B : Type*} [CommRing A] [CommRing B] [Algebra ℝ A] [Algebra ℝ B]
    [Module.Free ℝ A] [Module.Finite ℝ A] [Module.Free ℝ B] [Module.Finite ℝ B] (x : A × B) :
    Algebra.norm ℝ x = Algebra.norm ℝ x.1 * Algebra.norm ℝ x.2 := by
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_prodMap]
  congr 1
end PIW.MinkowskiIdealBound.MinkR
