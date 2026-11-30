-- Prove2me | Theorems.hex_1f.hex_17.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_fin_cons_ne
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.fin_cons_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:31:52.619889+00:00
-- url     : https://prove2.me/theorems/1f1731fd-ec1b-43df-b553-4f9ee22e3b40
-- title:
--   TZ: fin cons ne
-- statement:
--   The TZ construction uses the fin cons ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L162-L166

import Mathlib
import Definitions.hex_10.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_MzMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Module
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SmoothPartitionUnityBasic PositivityTheory.KB.SmoothPartitionUnityBasic.TZ
variable {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.fin_cons_ne {y0 : ℝ} {y : Fin d → ℝ} (hy : y ≠ 0) : (Fin.cons y0 y : Fin (d + 1) → ℝ) ≠ 0 := by sorry
