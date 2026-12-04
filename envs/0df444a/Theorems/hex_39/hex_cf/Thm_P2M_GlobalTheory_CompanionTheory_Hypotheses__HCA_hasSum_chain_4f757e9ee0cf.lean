-- Prove2me | Theorems.hex_39.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_chain_4f757e9ee0cf
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_chain_4f757e9ee0cf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:03:31.385485+00:00
-- url     : https://prove2.me/theorems/39cfa327-d562-57c7-8588-2127cec6371f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA has Sum chain 4f757e9ee0cf: P2 M Global Theory Companion Theory Hypotheses  HCA has Sum chain 4f757e9ee0cf
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA has Sum chain 4f757e9ee0cf construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA has Sum chain 4f757e9ee0cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L72-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AnalyticVectorExponentialSeries.lean#L72-L85

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_15.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVector
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_chain_4f757e9ee0cf {f : ℕ → ℝ → E} (hf : ∀ m s, HasDerivAt (f m) (f (m + 1) s) s) {a : ℕ → ℝ}
    (ha : ∀ m, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖f m s‖ ≤ a m)
    (hs : Summable fun m : ℕ => a m / (m.factorial : ℝ)) :
    HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹) • f m 0) (f 0 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«hasSum_chain» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_hasSum_chain_4f757e9ee0cf
