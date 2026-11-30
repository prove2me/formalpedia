-- Prove2me | Theorems.hex_18.hex_e5.Thm_Formalism_FourierDecayAlt_P_JCTx5_cut_facts
-- name    : Formalism.FourierDecayAlt.P.JCTx5.cut_facts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:36:59.764476+00:00
-- url     : https://prove2.me/theorems/18e5d3d9-5029-5b0a-bc14-fb6e4fa84fb7
-- title:
--   JCTx5: cut facts
-- statement:
--   The JCTx5 construction uses the cut facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L425-L460
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean#L425-L460

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.JCTx5.cut_facts (U U' : ℕ → ℝ) (k l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ k)
    (hgap : ∀ i, 1 ≤ i → i ≤ k - 1 →
      U (i + 1) ≤ U i - 1 ∧ U' (i + 1) ≤ U' i - 1 ∧ U (i + 1) ≤ U' i - 1 ∧ U' (i + 1) ≤ U i - 1)
    (y : ℝ) (hy : U l + 2 ≤ -y ∧ -y ≤ U' l - 2) :
    (∀ i, 1 ≤ i → i ≤ k - 1 → ∀ ρi : ℝ, U (i + 1) + 1 / 2 ≤ ρi → U' (i + 1) + 1 / 2 ≤ ρi →
      ρi ≤ U i - 1 / 2 → ρi ≤ U' i - 1 / 2 → ∀ e : ℝ, -1 ≤ e → e ≤ 1 → y + e + ρi ≠ 0) ∧
    (∀ i, 1 ≤ i → i ≤ k → ∀ e : ℝ, -1 ≤ e → e ≤ 0 → y + e + 1 / 2 + U i ≠ 0 ∧ y + e + 1 / 2 + U' i ≠ 0) := by sorry
