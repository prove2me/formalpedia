-- Prove2me | Theorems.hex_14.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exists_bound_on_compact_412bf55d6b61
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exists_bound_on_compact_412bf55d6b61
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:04:53.207331+00:00
-- url     : https://prove2.me/theorems/1481ae76-7330-514c-ba00-ad368f6e5c7b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exists bound on compact 412bf55d6b61: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exists bound on compact 412bf55d6b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exists bound on compact 412bf55d6b61 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth exists bound on compact 412bf55d6b61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L82-L89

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exists_bound_on_compact_412bf55d6b61 [CompleteSpace H] (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε))
    {S : Set (Matrix (Fin n) (Fin n) ℂ)} (hS : IsCompact S) (hSU : S ⊆ UJset ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ h ∈ S, ‖π h‖ ≤ B := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«exists_bound_on_compact» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_exists_bound_on_compact_412bf55d6b61
