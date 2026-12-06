-- Prove2me | Theorems.hex_19.hex_33.Thm_GlobalTheory_constantCoeff_cayOp_pow_cayDet_pow
-- name    : GlobalTheory.constantCoeff_cayOp_pow_cayDet_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:13:12.512552+00:00
-- url     : https://prove2.me/theorems/1933b71f-dca3-5d5e-bee2-81cbdffb6d3d
-- title:
--   Global Theory: constant Coeff cay Op pow cay Det pow
-- statement:
--   The Global Theory construction uses the constant Coeff cay Op pow cay Det pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPow.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConstantCoeffCayleyOperatorPowDeterminantPow.lean#L33-L45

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

theorem GlobalTheory.constantCoeff_cayOp_pow_cayDet_pow : ∀ (p q : ℕ),
    constantCoeff ((cayOp p ℂ ^ q) (cayDet p ℂ ^ q)) =
      ∏ i ∈ Finset.range p, (((q + i).factorial : ℂ) / i.factorial) := by sorry
