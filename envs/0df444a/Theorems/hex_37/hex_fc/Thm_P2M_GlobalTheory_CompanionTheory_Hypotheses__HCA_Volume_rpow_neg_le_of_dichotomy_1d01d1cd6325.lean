-- Prove2me | Theorems.hex_37.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_rpow_neg_le_of_dichotomy_1d01d1cd6325
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_rpow_neg_le_of_dichotomy_1d01d1cd6325
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:06.083889+00:00
-- url     : https://prove2.me/theorems/37fc924d-6761-585f-b307-dc6a605987ba
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Volume rpow neg le of dichotomy 1d01d1cd6325: P2 M Global Theory Companion Theory Hypotheses  HCA Volume rpow neg le of dichotomy 1d01d1cd6325
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Volume rpow neg le of dichotomy 1d01d1cd6325 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Volume rpow neg le of dichotomy 1d01d1cd6325 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L44-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RpowNegLeOfDichotomy.lean#L44-L67

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_04.hex_70.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_OneAddHsInvPowLintegralLtTop
import Definitions.hex_0e.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RpowNegLeOfDichotomy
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_rpow_neg_le_of_dichotomy_1d01d1cd6325 {w b' : ℝ} {s : ℕ} (hw : w = 0 ∨ 1 ≤ w) (hb : (s : ℝ) ≤ b') :
    w ^ (-b') ≤ ((2 : ℝ) ^ b' + 1) * ((1 + w)⁻¹) ^ s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Volume».«rpow_neg_le_of_dichotomy» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Volume_rpow_neg_le_of_dichotomy_1d01d1cd6325
