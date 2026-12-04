-- Prove2me | Theorems.hex_0e.hex_48.Thm_UpperTheory_TP_RP_der_pow_mul
-- name    : UpperTheory.TP.RP.der_pow_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:19.25059+00:00
-- url     : https://prove2.me/theorems/0e486cea-e90e-5c14-b6ed-7ac2c1da7ea7
-- title:
--   RP: der pow mul
-- statement:
--   The RP construction uses the der pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/LinDer.lean#L96-L116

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem UpperTheory.TP.RP.der_pow_mul (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)) (n : ℕ) (P Q : MvPolynomial σ ℂ) :
    ((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ n) (P * Q) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 •
        (((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ ij.1) P *
          ((D : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) ^ ij.2) Q) := by sorry
