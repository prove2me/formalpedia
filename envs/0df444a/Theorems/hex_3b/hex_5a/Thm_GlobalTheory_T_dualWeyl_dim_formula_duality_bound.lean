-- Prove2me | Theorems.hex_3b.hex_5a.Thm_GlobalTheory_T_dualWeyl_dim_formula_duality_bound
-- name    : GlobalTheory.T.dualWeyl_dim_formula_duality_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:04:54.852348+00:00
-- url     : https://prove2.me/theorems/3b5a0bc6-449d-548b-90bd-2c0868495485
-- title:
--   T: dual Weyl dim formula duality bound
-- statement:
--   The T construction uses the dual Weyl dim formula duality bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_5b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBoundStatement
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dualWeyl_dim_formula_duality_bound : ∀ (n : ℕ) (la : Fin n → ℕ), Antitone la → (dim la : ℚ) = Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) ∧ (∀ s : ℕ, (∀ i, la i ≤ s) → dim (fun i => s - la (Fin.rev i)) = dim la) ∧ ∀ w : ℤ, (dim la : ℝ) ≤ ((∑ i, |((la i : ℤ) : ℝ) - w|) + 1) ^ n.choose 2 := by sorry
