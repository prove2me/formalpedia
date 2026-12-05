-- Prove2me | Theorems.hex_28.hex_f7.Thm_GlobalTheory_T_finite_skewHermitian_valuationMax_quot_sum
-- name    : GlobalTheory.T.finite_skewHermitian_valuationMax_quot_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:29:59.018008+00:00
-- url     : https://prove2.me/theorems/28f76fad-596f-57d4-a97e-262676c2214e
-- title:
--   T: finite skew Hermitian valuation Max quot sum
-- statement:
--   The T construction uses the finite skew Hermitian valuation Max quot sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteSkewHermitianValuationMaxQuotSumStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteSkewHermitianValuationMaxQuotSumStatement.lean#L9-L12

import Mathlib
import Definitions.hex_10.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteSkewHermitianValuationMaxQuotSum
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_26.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteSkewHermitianValuationMaxQuotSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_skewHermitian_valuationMax_quot_sum : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L), Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) → (∀ K : ℕ, ∃ R : Finset L, (∀ r ∈ R, r ∈ Formalism.UG.intL L) ∧ ∀ c ∈ Formalism.UG.intL L, ∃ r ∈ R, Valued.v (c - r) ≤ Valued.v ϖ ^ K) →
  ∀ (r : ℕ) (e : Fin r → ℕ), Finite (↥(GlobalTheory.Hk3.GramSep.gam σ ϖ e) ⧸
    (GlobalTheory.Hk3.GramSep.gam0 σ ϖ e).addSubgroupOf (GlobalTheory.Hk3.GramSep.gam σ ϖ e)) := by sorry
