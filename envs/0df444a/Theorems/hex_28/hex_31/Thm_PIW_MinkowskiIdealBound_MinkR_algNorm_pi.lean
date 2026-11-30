-- Prove2me | Theorems.hex_28.hex_31.Thm_PIW_MinkowskiIdealBound_MinkR_algNorm_pi
-- name    : PIW.MinkowskiIdealBound.MinkR.algNorm_pi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:23:01.4759+00:00
-- url     : https://prove2.me/theorems/2831d738-70da-4a88-a051-7385346ac34d
-- title:
--   Mink R: alg Norm pi
-- statement:
--   The Mink R construction uses the alg Norm pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/MinkReal.lean#L19-L24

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

theorem PIW.MinkowskiIdealBound.MinkR.algNorm_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Free ℝ A] [Module.Finite ℝ A] (x : ι → A) :
    Algebra.norm ℝ x = ∏ i, Algebra.norm ℝ (x i) := by sorry
