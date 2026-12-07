-- Prove2me | Theorems.hex_07.hex_95.Thm_GlobalTheory_CayleyBlock_cayOp_pow_eq_sum
-- name    : GlobalTheory.CayleyBlock.cayOp_pow_eq_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T18:52:47.543533+00:00
-- url     : https://prove2.me/theorems/079527e5-0e22-5d5a-8b3e-48a7e9a615cb
-- title:
--   Cayley Block: cay Op pow eq sum
-- statement:
--   The Cayley Block construction uses the cay Op pow eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CayleyOperatorPowEqSignedSumPartialDerivs.lean#L31-L41

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_da.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockGraph
import Definitions.hex_66.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CayleyOperatorPowEqSignedSumPartialDerivs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.PGsh GlobalTheory.CayleyBlock
set_option autoImplicit false
open GlobalTheory GlobalTheory.CayleyBlock

theorem GlobalTheory.CayleyBlock.cayOp_pow_eq_sum (p q : ℕ) :
    cayOp p ℂ ^ q = ∑ τ : Fin q → Equiv.Perm (Fin p), sgnProd τ • dList (smallList τ) := by sorry
