-- Prove2me | Theorems.hex_3b.hex_72.Thm_GlobalTheory_prod_succ_mul_factorial
-- name    : GlobalTheory.prod_succ_mul_factorial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:13:14.251488+00:00
-- url     : https://prove2.me/theorems/3b721cf9-6f95-5406-bcba-fa30ced26889
-- title:
--   Global Theory: prod succ mul factorial
-- statement:
--   The Global Theory construction uses the prod succ mul factorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPow.lean#L24-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPow.lean#L24-L31

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_ef.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstantCoeffCayleyOperatorPowDeterminantPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
open GlobalTheory

theorem GlobalTheory.prod_succ_mul_factorial (j q : ℕ) :
    (∏ t ∈ Finset.range q, (1 + t + j)) * j.factorial = (q + j).factorial := by sorry
