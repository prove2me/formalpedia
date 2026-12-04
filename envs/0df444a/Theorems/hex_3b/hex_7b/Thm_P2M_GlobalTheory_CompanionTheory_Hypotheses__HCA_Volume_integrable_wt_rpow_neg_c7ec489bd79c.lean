-- Prove2me | Theorems.hex_3b.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_integrable_wt_rpow_neg_c7ec489bd79c
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_integrable_wt_rpow_neg_c7ec489bd79c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:04.496806+00:00
-- url     : https://prove2.me/theorems/3b7b2a86-758c-5b96-bc98-9f55ba2a60f4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Volume integrable wt rpow neg c7ec489bd79c: P2 M Global Theory Companion Theory Hypotheses  HCA Volume integrable wt rpow neg c7ec489bd79c
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Volume integrable wt rpow neg c7ec489bd79c construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Volume integrable wt rpow neg c7ec489bd79c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L69-L98

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_04.hex_70.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_OneAddHsInvPowLintegralLtTop
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Volume
open MeasureTheory

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_integrable_wt_rpow_neg_c7ec489bd79c {n : ℕ} (ε : Fin n → Bool) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ b' : ℝ, b ≤ b' →
      MeasureTheory.Integrable (fun g : UJ ε => wt (uMat g) ^ (-b')) (Formalism.REAL.muG ε).inv := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Volume».«integrable_wt_rpow_neg» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_integrable_wt_rpow_neg_c7ec489bd79c
