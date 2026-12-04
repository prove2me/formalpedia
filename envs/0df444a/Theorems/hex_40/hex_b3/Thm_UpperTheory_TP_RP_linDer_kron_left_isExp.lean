-- Prove2me | Theorems.hex_40.hex_b3.Thm_UpperTheory_TP_RP_linDer_kron_left_isExp
-- name    : UpperTheory.TP.RP.linDer_kron_left_isExp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:14.28349+00:00
-- url     : https://prove2.me/theorems/40b3f1f8-7086-5120-98ee-c5ed7678b95b
-- title:
--   RP: lin Der kron left is Exp
-- statement:
--   The RP construction uses the lin Der kron left is Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L284-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L284-L291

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
open scoped Kronecker
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem UpperTheory.TP.RP.linDer_kron_left_isExp (Y : Matrix α α ℂ) :
    IsExp ((linDer (Y ⊗ₖ (1 : Matrix β β ℂ)) :
        Derivation ℂ (MvPolynomial (α × β) ℂ) (MvPolynomial (α × β) ℂ)) :
          MvPolynomial (α × β) ℂ →ₗ[ℂ] MvPolynomial (α × β) ℂ)
      (linSub (NormedSpace.exp Y ⊗ₖ (1 : Matrix β β ℂ))).toLinearMap := by sorry
