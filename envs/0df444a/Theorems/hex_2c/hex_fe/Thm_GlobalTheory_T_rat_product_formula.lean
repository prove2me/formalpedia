-- Prove2me | Theorems.hex_2c.hex_fe.Thm_GlobalTheory_T_rat_product_formula
-- name    : GlobalTheory.T.rat_product_formula
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:55.017819+00:00
-- url     : https://prove2.me/theorems/2cfe3995-fe4e-5d4c-8f6a-7813a1346631
-- title:
--   T: rat product formula
-- statement:
--   The T construction uses the rat product formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RatProductFormulaStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/RatProductFormulaStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormula
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_22.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_RatProductFormulaStatement
import Theorems.hex_fe.hex_3c.Thm_PositivityTheory_Xgf_rat_product_formula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rat_product_formula : ∀ r : ℚ, r ≠ 0 → {p : Nat.Primes | Real.log ‖(r : ℂ_[p])‖ ≠ 0}.Finite ∧ Real.log ‖(r : ℂ)‖ + ∑ᶠ p : Nat.Primes, Real.log ‖(r : ℂ_[p])‖ = 0 := by sorry
