-- Prove2me | Theorems.hex_2a.hex_6f.Thm_PositivityTheory_KB_SmoothPartitionUnityBasic_TZ_sym_of_herm
-- name    : PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sym_of_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:20:03.850608+00:00
-- url     : https://prove2.me/theorems/2a6f90f2-2fda-5b9f-bdee-56dabd9a3b6f
-- title:
--   TZ: sym of herm
-- statement:
--   The TZ construction uses the sym of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L129-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/MzMulEqOne.lean#L129-L130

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

theorem PositivityTheory.KB.SmoothPartitionUnityBasic.TZ.sym_of_herm (hs : G.IsHermitian) (i j : Fin (d + 1)) : G j i = G i j := by sorry
