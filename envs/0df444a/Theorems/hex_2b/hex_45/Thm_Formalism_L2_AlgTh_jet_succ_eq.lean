-- Prove2me | Theorems.hex_2b.hex_45.Thm_Formalism_L2_AlgTh_jet_succ_eq
-- name    : Formalism.L2.AlgTh.jet_succ_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:52.521153+00:00
-- url     : https://prove2.me/theorems/2b454faa-d39a-53a2-b043-498d76948889
-- title:
--   Alg Th: jet succ eq
-- statement:
--   The Alg Th construction uses the jet succ eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LogDerivativeJetsIntegral.lean#L8-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/LogDerivativeJetsIntegral.lean#L8-L35

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_50.hex_c1.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_LogDerivativeJetsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh

theorem Formalism.L2.AlgTh.jet_succ_eq {K : Type} [Field K] [CharZero K] (F a : PowerSeries K)
    (h : PowerSeries.derivative K F = a * F) (i : ℕ) :
    (((i + 1).factorial : ℕ) : K) * PowerSeries.coeff (i + 1) F =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ((i.choose p.1 : ℕ) : K) *
        ((((p.1).factorial : ℕ) : K) * PowerSeries.coeff p.1 a) *
        ((((p.2).factorial : ℕ) : K) * PowerSeries.coeff p.2 F) := by sorry
