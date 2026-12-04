-- Prove2me | Theorems.hex_1c.hex_1c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_of_one_d2ec18b7fbe6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_of_one_d2ec18b7fbe6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:31:28.276871+00:00
-- url     : https://prove2.me/theorems/1c1c6ec4-3c46-5cdc-85c7-13c4a809e66c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Bracket of one d2ec18b7fbe6: P2 M Global Theory Companion Theory Hypotheses  HCA Bracket of one d2ec18b7fbe6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Bracket of one d2ec18b7fbe6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Bracket of one d2ec18b7fbe6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L48-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/DerivedActionCommutator.lean#L48-L48

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_49.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosedStatement
import Definitions.hex_ee.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionCommutator
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Bracket
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_of_one_d2ec18b7fbe6 : Matrix.of (one (n := n)) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«Bracket».«of_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Bracket_of_one_d2ec18b7fbe6
