-- Prove2me | Theorems.hex_2d.hex_7a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_pow_bound_b69cc6f237a0
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_pow_bound_b69cc6f237a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:10.227598+00:00
-- url     : https://prove2.me/theorems/2d7a28df-c506-55b9-aaf1-e506d721a2c3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth pow bound b69cc6f237a0: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth pow bound b69cc6f237a0
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth pow bound b69cc6f237a0 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth pow bound b69cc6f237a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L91-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L91-L106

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_pow_bound_b69cc6f237a0 (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) {h : Matrix (Fin n) (Fin n) ℂ} (hh : inUJ ε h)
    {B : ℝ} (hB : 0 ≤ B) (hb : ‖π h‖ ≤ B) (m : ℕ) :
    inUJ ε (h ^ m) ∧ ∀ x, ‖π (h ^ m) x‖ ≤ B ^ m * ‖x‖ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«pow_bound» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_pow_bound_b69cc6f237a0
