-- Prove2me | Theorems.hex_11.hex_ee.Thm_P2M_GlobalTheory_PoleExistence_exists_block_det_ge__6bf9ebcc18d3
-- name    : P2M_GlobalTheory_PoleExistence_exists_block_det_ge__6bf9ebcc18d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:32.890007+00:00
-- url     : https://prove2.me/theorems/11eed4e7-e89e-505f-8995-4531597a0bd1
-- title:
--   P2 M Global Theory Pole Existence exists block det ge  6bf9ebcc18d3: P2 M Global Theory Pole Existence exists block det ge  6bf9ebcc18d3
-- statement:
--   The P2 M Global Theory Pole Existence exists block det ge  6bf9ebcc18d3 construction uses the P2 M Global Theory Pole Existence exists block det ge  6bf9ebcc18d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockDetGe.lean#L34-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockDetGe.lean#L34-L72

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_FreeBallIffOfDimXEqZero
import Definitions.hex_9b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MulSgnMatMulConjTranspose
import Definitions.hex_f8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsSmoothStepSharpSlope
import Definitions.hex_94.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ContDiffAtLogMinorProd
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_f1.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_LeviVA
import Definitions.hex_e0.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockDetGe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PoleExistence
open GlobalTheory.Up GlobalTheory.MinorRatioNear

theorem P2M_GlobalTheory_PoleExistence_exists_block_det_ge__6bf9ebcc18d3 {r p : ℕ} (hp : p ≤ r) {c : ℝ} (hc : c < 1) : ∃ δ : ℝ, 0 < δ ∧
    ∀ g n : Matrix (Fin r) (Fin r) ℂ, g * sgnMat r p * gᴴ = sgnMat r p →
      (∀ a b, ‖(n - 1) a b‖ ≤ δ) →
      ‖(g.submatrix (Fin.castLE hp) (Fin.castLE hp)).det‖ * c ≤
        ‖((g * n).submatrix (Fin.castLE hp) (Fin.castLE hp)).det‖ := by sorry

alias «GlobalTheory».«PoleExistence».«exists_block_det_ge'» := P2M_GlobalTheory_PoleExistence_exists_block_det_ge__6bf9ebcc18d3
