-- Prove2me | Theorems.hex_19.hex_13.Thm_GlobalTheory_RectBlockVolume_volKO_real
-- name    : GlobalTheory.RectBlockVolume.volKO_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:33:53.570949+00:00
-- url     : https://prove2.me/theorems/19138700-157d-565f-b823-46a64459efd9
-- title:
--   Rect Block Volume: vol KO real
-- statement:
--   The Rect Block Volume construction uses the vol KO real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L104-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MatrixMeasureTopBlockIntegralGLMaxIdeal.lean#L104-L134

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
variable [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [BorelSpace k]

theorem GlobalTheory.RectBlockVolume.volKO_real (ν : Measure k) [ν.IsAddHaarMeasure] (r : ℕ) :
    (GlobalTheory.SplitWeil.volM ν (Fin r) (Fin r) (Units.val '' (GlobalTheory.SplitWeil.KO k (Fin r) : Set (GL (Fin r) k)))).toReal =
      (ν (𝒪[k] : Set k)).toReal ^ (r * r) *
        ∏ n ∈ Finset.Ioc 0 r, (1 - ((GlobalTheory.SplitWeil.resCard k : ℝ) ^ n)⁻¹) := by sorry
