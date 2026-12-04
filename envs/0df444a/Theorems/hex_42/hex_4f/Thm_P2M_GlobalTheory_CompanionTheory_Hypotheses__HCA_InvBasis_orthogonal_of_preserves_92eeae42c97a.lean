-- Prove2me | Theorems.hex_42.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_orthogonal_of_preserves_92eeae42c97a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_orthogonal_of_preserves_92eeae42c97a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:04:34.576989+00:00
-- url     : https://prove2.me/theorems/424ff4a9-f32c-5f39-9a0b-29db7d2e153c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis orthogonal of preserves 92eeae42c97a: P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis orthogonal of preserves 92eeae42c97a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis orthogonal of preserves 92eeae42c97a construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Inv Basis orthogonal of preserves 92eeae42c97a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsBasisLieOfOrthogonal.lean#L54-L65

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_d6.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LieAlgebraOfLinearGroupClosed
import Definitions.hex_5b.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsBasisLieOfOrthogonal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.InvBasis
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_orthogonal_of_preserves_92eeae42c97a {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {e : Fin d → E}
    (he : Orthonormal ℝ e) (f : Fin d → E) (hexp : ∀ i, f i = ∑ l, ⟪e l, f i⟫_ℝ • e l)
    (hf : ∀ i j, ⟪f i, f j⟫_ℝ = ⟪e i, e j⟫_ℝ) :
    (Matrix.of fun l i => ⟪e l, f i⟫_ℝ : Matrix (Fin d) (Fin d) ℝ)ᵀ * Matrix.of (fun l i => ⟪e l, f i⟫_ℝ) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«InvBasis».«orthogonal_of_preserves» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_InvBasis_orthogonal_of_preserves_92eeae42c97a
