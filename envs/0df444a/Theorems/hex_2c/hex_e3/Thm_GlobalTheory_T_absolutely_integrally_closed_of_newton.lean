-- Prove2me | Theorems.hex_2c.hex_e3.Thm_GlobalTheory_T_absolutely_integrally_closed_of_newton
-- name    : GlobalTheory.T.absolutely_integrally_closed_of_newton
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:48:36.347844+00:00
-- url     : https://prove2.me/theorems/2ce3551d-38f6-50c0-9ccf-079348abe51a
-- title:
--   T: absolutely integrally closed of newton
-- statement:
--   The T construction uses the absolutely integrally closed of newton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewtonStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsolutelyIntegrallyClosedOfNewtonStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b6.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewton
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_44.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsolutelyIntegrallyClosedOfNewtonStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.absolutely_integrally_closed_of_newton : ∀ {S : Type} [CommRing S] (ϖ : S) [IsAdicComplete (Ideal.span {ϖ}) S], Step ϖ → (∀ (z : S) (m d : ℕ), 0 < d → ϖ ^ (m * d) ∣ z ^ d → ϖ ^ m ∣ z) → Aic S := by sorry
