-- Prove2me | Theorems.hex_2a.hex_d0.Thm_GlobalTheory_HeckeTwo_LatSum_abs_le_absSum
-- name    : GlobalTheory.HeckeTwo.LatSum.abs_le_absSum
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:52:57.927579+00:00
-- url     : https://prove2.me/theorems/2ad0d30a-686a-4cca-9c4d-e5580ae4f7ce
-- title:
--   Lat Sum: abs le abs Sum
-- statement:
--   The Lat Sum construction uses the abs le abs Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableHeckeBalancedLatticeDoubleSum.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SummableHeckeBalancedLatticeDoubleSum.lean#L19-L20

import Mathlib
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OmegaFactorization
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_59.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableHeckeBalancedLatticeDoubleSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex
open scoped nonZeroDivisors ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization GlobalTheory.HeckeTwo
noncomputable section
open GlobalTheory GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.LatSum
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeckeTwo.LatSum.abs_le_absSum (x : F) (τ : Emb F) : |τ x| ≤ absSum x := by sorry
