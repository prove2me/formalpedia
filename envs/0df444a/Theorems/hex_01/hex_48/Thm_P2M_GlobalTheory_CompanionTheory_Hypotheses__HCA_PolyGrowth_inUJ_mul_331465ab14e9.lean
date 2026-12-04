-- Prove2me | Theorems.hex_01.hex_48.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_inUJ_mul_331465ab14e9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_inUJ_mul_331465ab14e9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:41.816535+00:00
-- url     : https://prove2.me/theorems/01488b9c-ddfc-5464-8253-01b54c0d8338
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth in UJ mul 331465ab14e9: P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth in UJ mul 331465ab14e9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth in UJ mul 331465ab14e9 construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Poly Growth in UJ mul 331465ab14e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L46-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PolyGrowthOfIsometricOnK.lean#L46-L50

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PosDefConjTransposeMulSelfEqExpPolynomial
import Definitions.hex_4a.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PolyGrowthOfIsometricOnK
import Theorems.hex_5e.hex_f6.Thm_GlobalTheory_KTypeExists_inUJ_mul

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_inUJ_mul_331465ab14e9 {a b : Matrix (Fin n) (Fin n) ℂ} (ha : inUJ ε a) (hb : inUJ ε b) : inUJ ε (a * b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«PolyGrowth».«inUJ_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_PolyGrowth_inUJ_mul_331465ab14e9
