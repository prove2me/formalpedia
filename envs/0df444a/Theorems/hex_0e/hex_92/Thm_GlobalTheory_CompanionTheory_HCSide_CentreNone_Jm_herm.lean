-- Prove2me | Theorems.hex_0e.hex_92.Thm_GlobalTheory_CompanionTheory_HCSide_CentreNone_Jm_herm
-- name    : GlobalTheory.CompanionTheory.HCSide.CentreNone.Jm_herm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:30:00.527998+00:00
-- url     : https://prove2.me/theorems/0e927baa-f9c6-579e-b252-6a0af203cb3e
-- title:
--   Centre None: Jm herm
-- statement:
--   The Centre None construction uses the Jm herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/ScalarOnComplement.lean#L13-L14

import Mathlib
import Definitions.hex_ab.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_MulExpOfMulEqZero
import Definitions.hex_c7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ScalarOnComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCSS GlobalTheory.CompanionTheory.HCSide
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HCSide GlobalTheory.CompanionTheory.HCSide.CentreNone
variable {n a : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.HCSide.CentreNone.Jm_herm (ε : Fin n → Bool) : (Jm ε)ᴴ = Jm ε := by sorry
