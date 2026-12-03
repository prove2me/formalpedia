-- Prove2me | Theorems.hex_30.hex_bd.Thm_GlobalTheory_NCyc_isAlgebraic_powerSeries_complex
-- name    : GlobalTheory.NCyc.isAlgebraic_powerSeries_complex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T23:21:36.103576+00:00
-- url     : https://prove2.me/theorems/30bd34d7-0e9b-595b-8113-18e426e86a45
-- title:
--   NCyc: is Algebraic power Series complex
-- statement:
--   The NCyc construction uses the is Algebraic power Series complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L314-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsSepClosedResidueFieldPowerSeriesComplex.lean#L314-L317

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_4c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsSepClosedResidueFieldPowerSeriesComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.NCyc
attribute [local instance] henselian_powerSeries_complex isSepClosed_residueField_powerSeries_complex

theorem GlobalTheory.NCyc.isAlgebraic_powerSeries_complex :
    Algebra.IsAlgebraic (PowerSeries ℂ) (AlgebraicClosure (FractionRing (PowerSeries ℂ))) := by sorry
