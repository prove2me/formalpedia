-- Prove2me | Theorems.hex_11.hex_df.Thm_PositivityTheory_KB_CentralizerFixed_intS_lin
-- name    : PositivityTheory.KB.CentralizerFixed.intS_lin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:03.976594+00:00
-- url     : https://prove2.me/theorems/11df7d49-adda-55b2-813e-c1e29775cbef
-- title:
--   Centralizer Fixed: int S lin
-- statement:
--   The Centralizer Fixed construction uses the int S lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L70-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L70-L76

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.CentralizerFixed.intS_lin {q : ℕ} (ω : Form (HS L N) q) (A : HS L N →L[ℝ] HS L N) (Y : Fin (q + 1) → HS L N) :
    intS ω (fun j => A (Y j)) = intS (fun h => (ω (A h)).compContinuousLinearMap A) Y := by sorry
