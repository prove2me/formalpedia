-- Prove2me | Theorems.hex_0b.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_exists_orthonormal_a8add3272e3d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_exists_orthonormal_a8add3272e3d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:03:25.031686+00:00
-- url     : https://prove2.me/theorems/0b3a7027-3a57-5e2e-9551-c29ee4660440
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis exists orthonormal a8add3272e3d: P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis exists orthonormal a8add3272e3d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis exists orthonormal a8add3272e3d construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis exists orthonormal a8add3272e3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L44-L52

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_exists_orthonormal_a8add3272e3d {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Submodule ℝ E)
    [FiniteDimensional ℝ W] :
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ W) ∧ Orthonormal ℝ e ∧ ∀ x ∈ W, x = ∑ i, ⟪e i, x⟫_ℝ • e i := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«InvBasis».«exists_orthonormal» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_exists_orthonormal_a8add3272e3d
