-- Prove2me | Theorems.hex_2f.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_mem_Kset_of_unitary_6adc868eb7a6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_mem_Kset_of_unitary_6adc868eb7a6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:52.753945+00:00
-- url     : https://prove2.me/theorems/2f1802e2-6148-5ab0-9570-3ae8eded1da8
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth mem Kset of unitary 6adc868eb7a6: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth mem Kset of unitary 6adc868eb7a6
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth mem Kset of unitary 6adc868eb7a6 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth mem Kset of unitary 6adc868eb7a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L214-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L214-L219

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_mem_Kset_of_unitary_6adc868eb7a6 {k : Matrix (Fin n) (Fin n) ℂ} (hk : inUJ ε k) (hu : kᴴ * k = 1) : k ∈ Kset ε := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«mem_Kset_of_unitary» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_mem_Kset_of_unitary_6adc868eb7a6
