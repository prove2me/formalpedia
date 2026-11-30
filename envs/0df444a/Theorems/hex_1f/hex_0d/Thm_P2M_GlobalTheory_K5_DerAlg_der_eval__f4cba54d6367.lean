-- Prove2me | Theorems.hex_1f.hex_0d.Thm_P2M_GlobalTheory_K5_DerAlg_der_eval__f4cba54d6367
-- name    : P2M_GlobalTheory_K5_DerAlg_der_eval__f4cba54d6367
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:28:41.19284+00:00
-- url     : https://prove2.me/theorems/1f0d5ec9-5beb-5726-b102-e671ceebf682
-- title:
--   P2 M Global Theory K5 Der Alg der eval  f4cba54d6367: P2 M Global Theory K5 Der Alg der eval  f4cba54d6367
-- statement:
--   The P2 M Global Theory K5 Der Alg der eval  f4cba54d6367 construction uses the P2 M Global Theory K5 Der Alg der eval  f4cba54d6367 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationEqZeroOfIsAlgebraicOverPadicIntegers.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationEqZeroOfIsAlgebraicOverPadicIntegers.lean#L27-L38

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationEqZeroOfIsAlgebraicOverPadicIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DerAlg
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_DerAlg_der_eval__f4cba54d6367 (E : Derivation ℤ Ω Ω)
    (hE : ∀ r : ℤ_[p], E (algebraMap (O0 p) Ω (algebraMap ℤ_[p] (O0 p) r)) = 0)
    (x : Ω) (Q : ℤ_[p][X]) :
    E (eval₂ (phiZ p Ω) x Q) = eval₂ (phiZ p Ω) x (derivative Q) * E x := by sorry

alias «GlobalTheory».«K5».«DerAlg».«der_eval₂» := P2M_GlobalTheory_K5_DerAlg_der_eval__f4cba54d6367
