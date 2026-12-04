-- Prove2me | Theorems.hex_26.hex_db.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_sum_c42bdb07c968
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_sum_c42bdb07c968
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:37.342333+00:00
-- url     : https://prove2.me/theorems/26dbd2e2-94ab-5eb8-afa1-f0f7a73b03a5
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec sum c42bdb07c968: P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec sum c42bdb07c968
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec sum c42bdb07c968 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Word Expand is Smooth Vec sum c42bdb07c968 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LieBasisCoordinateGrowthBound.lean#L29-L36

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_fa.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditive
import Definitions.hex_ce.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieBasisCoordinateGrowthBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.WordExpand
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_sum_c42bdb07c968 {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → H)
    (hf : ∀ i, IsSmoothVec G π (f i)) : IsSmoothVec G π (∑ i ∈ s, c i • f i) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«WordExpand».«isSmoothVec_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_WordExpand_isSmoothVec_sum_c42bdb07c968
