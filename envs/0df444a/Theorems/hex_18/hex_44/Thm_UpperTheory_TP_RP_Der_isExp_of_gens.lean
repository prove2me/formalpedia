-- Prove2me | Theorems.hex_18.hex_44.Thm_UpperTheory_TP_RP_Der_isExp_of_gens
-- name    : UpperTheory.TP.RP.Der.isExp_of_gens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:04:13.08546+00:00
-- url     : https://prove2.me/theorems/1844290e-eb75-53a4-a7d8-3a65ae894b53
-- title:
--   Der: is Exp of gens
-- statement:
--   The Der construction uses the is Exp of gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L135-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/ExpDer.lean#L135-L146

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_70.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealLift
noncomputable section
open UpperTheory UpperTheory.TP UpperTheory.TP.RP UpperTheory.TP.RP.Der
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem UpperTheory.TP.RP.Der.isExp_of_gens {σ : Type} (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (h : ∀ i, Good D (MvPolynomial.X i) (φ (MvPolynomial.X i))) :
    IsExp D.toLinearMap φ.toLinearMap := by sorry
