-- Prove2me | Theorems.hex_23.hex_ee.Thm_GlobalTheory_T_latticeRelativeLength_smul_eq_rank_mul_valuation
-- name    : GlobalTheory.T.latticeRelativeLength_smul_eq_rank_mul_valuation
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:49:04.861722+00:00
-- url     : https://prove2.me/theorems/23ee4866-f4f1-5fd4-b763-acca39a5493d
-- title:
--   T: lattice Relative Length smul eq rank mul valuation
-- statement:
--   The T construction uses the lattice Relative Length smul eq rank mul valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRelativeLengthSmulEqRankMulValuationStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRelativeLengthSmulEqRankMulValuationStatement.lean#L8-L9

import Mathlib
import Definitions.hex_2f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRelativeLengthSmulEqRankMulValuation
import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_05.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRelativeLengthSmulEqRankMulValuationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.latticeRelativeLength_smul_eq_rank_mul_valuation : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (M : Type) [AddCommGroup M] [Module (Int0 v) M], (∀ (c : Int0 v) (x : M), c ≠ 0 → c • x = 0 → x = 0) → ∀ (X : Submodule (Int0 v) M), Module.Finite (Int0 v) X → ∀ (c : Int0 v) (r : ℝ), v (c : C) = r → RelLen v (X.map (LinearMap.lsmul (Int0 v) M c)) X ((finrank (Int0 v) X : ℝ) * r) := by sorry
