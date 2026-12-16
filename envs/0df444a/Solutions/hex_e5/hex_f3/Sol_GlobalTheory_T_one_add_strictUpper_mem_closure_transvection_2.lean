-- Prove2me | solution 2 for GlobalTheory.T.one_add_strictUpper_mem_closure_transvection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:59.617052+00:00
-- url     : https://prove2.me/submissions/04a4f099-d795-4830-95db-d0a3db09f8ce

import Mathlib
import Definitions.hex_34.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvection
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_d3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvectionStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_13.hex_69.Thm_GlobalTheory_UpperTransvection_upper_mem_closure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R), (∀ a b, b ≤ a → c a b = 0) → 1 + c ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by
  first | exact @GlobalTheory.UpperTransvection.upper_mem_closure | exact GlobalTheory.UpperTransvection.upper_mem_closure | (intros; apply GlobalTheory.UpperTransvection.upper_mem_closure <;> assumption)
end _root_.GlobalTheory.T
