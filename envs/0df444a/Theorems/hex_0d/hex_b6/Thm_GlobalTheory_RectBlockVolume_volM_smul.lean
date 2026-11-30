-- Prove2me | Theorems.hex_0d.hex_b6.Thm_GlobalTheory_RectBlockVolume_volM_smul
-- name    : GlobalTheory.RectBlockVolume.volM_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:50:40.431867+00:00
-- url     : https://prove2.me/theorems/0db665ed-ab7a-4cf1-9f78-ab1b2779964c
-- title:
--   Rect Block Volume: vol M smul
-- statement:
--   The Rect Block Volume construction uses the vol M smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L91-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L91-L100

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_03.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockVolumeProd
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixEntrywiseProductMeasureUniformizerPowerBox
import Definitions.hex_b4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepIdentities
import Definitions.hex_4d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValTwoBlockParahoricInfTorusConjBlockwise
import Definitions.hex_e2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MatrixMeasureTopBlockIntegralGLMaxIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.IndefR.Datum
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.RectBlockVolume
open ValuativeRel
variable {k : Type} [MeasurableSpace k]

theorem GlobalTheory.RectBlockVolume.volM_smul (ν : Measure k) [SigmaFinite ν] (c : ℝ≥0) (m n : Type) [Fintype m] [Fintype n] :
    GlobalTheory.SplitWeil.volM ((c : ℝ≥0∞) • ν) m n =
      ((c : ℝ≥0∞) ^ (Fintype.card n * Fintype.card m)) • GlobalTheory.SplitWeil.volM ν m n := by sorry
