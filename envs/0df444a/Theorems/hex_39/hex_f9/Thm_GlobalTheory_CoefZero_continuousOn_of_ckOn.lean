-- Prove2me | Theorems.hex_39.hex_f9.Thm_GlobalTheory_CoefZero_continuousOn_of_ckOn
-- name    : GlobalTheory.CoefZero.continuousOn_of_ckOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:55:48.528032+00:00
-- url     : https://prove2.me/theorems/39f9bc23-4ed2-5c05-8766-6978a9bc4af1
-- title:
--   Coef Zero: continuous On of ck On
-- statement:
--   The Coef Zero construction uses the continuous On of ck On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BaseRepCapelliEigenDual.lean#L23-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BaseRepCapelliEigenDual.lean#L23-L32

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_a4.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Jets_TauZero
import Definitions.hex_51.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingGapDecayStatement
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSettingUniformConstantStatement
import Definitions.hex_f3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliKFiniteCoefficient
import Definitions.hex_8d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselPeriodAdjointPairStatement
import Definitions.hex_e3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRegularRepBesselBigCellVectorEqBesselStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqBigCellNormSqStatement
import Definitions.hex_41.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AemeasurableBesselNormIntegrandBigCellStatement
import Definitions.hex_51.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFamilyFunctionalsStatement
import Definitions.hex_a0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FamilyThroughDiscreteSeries
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumericalFamilyShapeGaps
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigenDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CoefZero
open Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal Matrix.Norms.Elementwise

theorem GlobalTheory.CoefZero.continuousOn_of_ckOn {k r : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m : ℕ∞}
    {f : _root_.Formalism.FourierDecayAlt.B.Mat k r → E} (h : _root_.Formalism.FourierDecayAlt.B.CkOn m (_root_.Formalism.FourierDecayAlt.B.GV k r) f) : ContinuousOn f (_root_.Formalism.FourierDecayAlt.B.GV k r) := by sorry
