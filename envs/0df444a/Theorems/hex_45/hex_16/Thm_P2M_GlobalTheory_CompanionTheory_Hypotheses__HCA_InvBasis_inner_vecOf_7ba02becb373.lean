-- Prove2me | Theorems.hex_45.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_vecOf_7ba02becb373
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_vecOf_7ba02becb373
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:19.133397+00:00
-- url     : https://prove2.me/theorems/4516bae8-cca2-5243-89ae-12eb1cbb5fc1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner vec Of 7ba02becb373: P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner vec Of 7ba02becb373
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner vec Of 7ba02becb373 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis inner vec Of 7ba02becb373 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L22-L28

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_d6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosed
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.InvBasis
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_vecOf_7ba02becb373 (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ⟪vecOf X, vecOf Y⟫_ℝ = (Xᴴ * Y).trace.re := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«InvBasis».«inner_vecOf» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_inner_vecOf_7ba02becb373
