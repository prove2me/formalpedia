-- Prove2me | Theorems.hex_11.hex_41.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_entry_sq_le_wt_91e4d55728b7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_entry_sq_le_wt_91e4d55728b7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:51.105706+00:00
-- url     : https://prove2.me/theorems/1141b3fa-a42a-554f-ad2d-cde2c64ab802
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth entry sq le wt 91e4d55728b7: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth entry sq le wt 91e4d55728b7
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth entry sq le wt 91e4d55728b7 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth entry sq le wt 91e4d55728b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L21-L26

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.PolyGrowth
variable {n : ℕ} {ε : Fin n → Bool}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_entry_sq_le_wt_91e4d55728b7 (g : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖g i j‖ ^ 2 ≤ wt g := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«entry_sq_le_wt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_entry_sq_le_wt_91e4d55728b7
