-- Prove2me | Theorems.hex_38.hex_3a.Thm_UpperTheory_TP_RP_dual_eq_top_of_sep
-- name    : UpperTheory.TP.RP.dual_eq_top_of_sep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:29.586689+00:00
-- url     : https://prove2.me/theorems/383a58e0-bca7-5a54-8d72-829166947bcb
-- title:
--   RP: dual eq top of sep
-- statement:
--   The RP construction uses the dual eq top of sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L50-L58

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b4.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_LinDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.RealLift
open UpperTheory UpperTheory.TP UpperTheory.TP.RP

theorem UpperTheory.TP.RP.dual_eq_top_of_sep {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ (Module.Dual ℂ M)) (h : ∀ x : M, (∀ f ∈ W, f x = 0) → x = 0) : W = ⊤ := by sorry
