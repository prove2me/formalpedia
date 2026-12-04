-- Prove2me | Theorems.hex_3a.hex_89.Thm_GlobalTheory_BrCompare_eq_zmon_mul_emb_of_homogeneous
-- name    : GlobalTheory.BrCompare.eq_zmon_mul_emb_of_homogeneous
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:58.413395+00:00
-- url     : https://prove2.me/theorems/3a896b3d-e381-5a04-adda-1aaf080a552e
-- title:
--   Br Compare: eq zmon mul emb of homogeneous
-- statement:
--   The Br Compare construction uses the eq zmon mul emb of homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastRowTopComponentDualWeylEqMonomialMul.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LastRowTopComponentDualWeylEqMonomialMul.lean#L18-L29

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_84.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastRowTopComponentDualWeylEqMonomialMul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
open GlobalTheory GlobalTheory.BrCompare

theorem GlobalTheory.BrCompare.eq_zmon_mul_emb_of_homogeneous {K : Type} [Field K] {n : ℕ} (b : Fin n → ℕ) (H : BP K n)
    (hH : IsWeightedHomogeneous (zW n) H (fun s => (b s : ℤ))) : ∃ f, H = zmon K n b * emb K n f := by sorry
