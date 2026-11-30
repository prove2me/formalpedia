-- Prove2me | Theorems.hex_03.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Top_degFl_pk_mul_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Top.degFl_pk_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:18:03.193095+00:00
-- url     : https://prove2.me/theorems/031c2718-6673-4fa8-84b2-d3d75a631b11
-- title:
--   Top: deg Fl pk mul eq zero
-- statement:
--   The Top construction uses the deg Fl pk mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagDegreePowerSumMulZero.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FlagDegreePowerSumMulZero.lean#L8-L9

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_52.hex_42.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePowerSumMulZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top

theorem GlobalTheory.CompanionTheory.Ar.Top.degFl_pk_mul_eq_zero : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (τ : Ψ) (k : ℕ) (G : RP Ψ N), 1 ≤ k → degFl (pk τ k * G) = 0 := by sorry
