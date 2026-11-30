-- Prove2me | Theorems.hex_31.hex_b1.Thm_EtaRepeats
-- name    : EtaRepeats
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:56:55.506929+00:00
-- url     : https://prove2.me/theorems/31b17b86-58e7-5470-8b96-027de96a71a2
-- title:
--   Eta Repeats: Eta Repeats
-- statement:
--   The Eta Repeats construction uses the Eta Repeats property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EtaRepeats.lean#L14-L115
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/EtaRepeats.lean#L14-L115

import Definitions.hex_81.hex_a6.Def_Tablet_psi
import Definitions.hex_d0.hex_43.Def_Tablet_PSFamily
import Definitions.hex_7a.hex_8e.Def_Tablet_CurveLenMeasurable
import Definitions.hex_3c.hex_90.Def_Tablet_CurveRestrictTotAgrees
import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Definitions.hex_20.hex_81.Def_Tablet_CurveRestrictTotMeasurable
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_34.hex_7d.Def_Tablet_PsiReindex
import Definitions.hex_1e.hex_b9.Def_Tablet_PsiMeasurable
import Definitions.hex_73.hex_8c.Def_Tablet_EtaRepeats
import Theorems.hex_fb.hex_ef.Thm_CurveLenMeasurable
import Theorems.hex_8f.hex_ab.Thm_CurveRestrictTotAgrees
import Theorems.hex_90.hex_d8.Thm_CurveRestrictTotMeasurable
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_45.hex_b9.Thm_PsiMeasurable
import Theorems.hex_de.hex_98.Thm_PsiReindex

set_option autoImplicit false
open MeasureTheory

theorem EtaRepeats {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (T : Form1 E → ℝ) (F : PSFamily T)
    (m : ℕ) (hm : 0 < m) (Q : Finset E) (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (l : ℕ) (hl : 0 < l) :
    ∫ γ, (l : ℝ)⁻¹ * psi (m * l) Q ε C γ ∂(F.eta l)
      = ∫ γ, psi m Q ε C γ ∂(F.eta 1) := by sorry
