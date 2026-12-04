-- Prove2me | Theorems.hex_38.hex_a4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_sumSq_17b1e59165a7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_sumSq_17b1e59165a7
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:36.542238+00:00
-- url     : https://prove2.me/theorems/38a47d84-6219-5d20-be97-e422fefcfec6
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm sum Sq 17b1e59165a7: P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm sum Sq 17b1e59165a7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm sum Sq 17b1e59165a7 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Nelson comm sum Sq 17b1e59165a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NelsonExistsWordGrowthConstant.lean#L48-L58

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_sumSq_17b1e59165a7 (X : Fin d → Module.End ℂ M) (c : Fin d → Fin d → Fin d → ℂ)
    (hc : ∀ i j, X i * X j - X j * X i = ∑ l, c i j l • X l) (j : Fin d) :
    (∑ i, X i * X i) * X j - X j * (∑ i, X i * X i) =
      ∑ i, ∑ m, c i j m • (X i * X m + X m * X i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Nelson».«comm_sumSq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_comm_sumSq_17b1e59165a7
