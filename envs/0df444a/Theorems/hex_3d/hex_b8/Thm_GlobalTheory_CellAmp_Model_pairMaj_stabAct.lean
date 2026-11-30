-- Prove2me | Theorems.hex_3d.hex_b8.Thm_GlobalTheory_CellAmp_Model_pairMaj_stabAct
-- name    : GlobalTheory.CellAmp.Model.pairMaj_stabAct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:40:46.161208+00:00
-- url     : https://prove2.me/theorems/3db89b16-8344-5c68-a617-344a5e51d577
-- title:
--   Model: pair Maj stab Act
-- statement:
--   The Model construction uses the pair Maj stab Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L45-L48

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellAmp GlobalTheory.CellAmp.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal

theorem GlobalTheory.CellAmp.Model.pairMaj_stabAct {k r : ℕ} (γ a : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (hγ : IsUnit γ.det)
    (ha : IsUnit a.det) (b : ℝ) (p : _root_.Formalism.MainNotions.S.PairSp k r) : _root_.GlobalTheory.CellAmp.pairMaj γ b (_root_.Formalism.MainNotions.S.stabAct γ a p) = _root_.GlobalTheory.CellAmp.pairMaj γ b p := by sorry
