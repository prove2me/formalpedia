-- Prove2me | solution 1 for GlobalTheory.BranchFormula.projVV_blockAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:00.513089+00:00
-- url     : https://prove2.me/submissions/5a34b5dc-9e32-4a94-b314-bc8593cfc931

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Theorems.hex_90.hex_07.Thm_GlobalTheory_BranchFormula_eq_of_fockB
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_BranchFormula_fockB_projVV
import Theorems.hex_ec.hex_1d.Thm_GlobalTheory_BranchFormula_fockB_blockAct
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_BranchFormula_blockAct_mem_VV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
variable (K : Type) [Field K] (ι : Type) {N n : ℕ} (hN : N = n + 1)
variable {K ι} [Fintype ι] [CharZero K]
namespace GlobalTheory.BranchFormula
theorem _root_.solution (sg : ι → DomWeight n) (U : ι → Matrix (Fin n) (Fin n) K) (F : Pol K ι n) :
    (projVV sg (Formalism.GradedWeylDivisibility.blockAct K U F) : Pol K ι n) = Formalism.GradedWeylDivisibility.blockAct K U (projVV sg F : Pol K ι n) := by
  have := eq_of_fockB sg (x := projVV sg (Formalism.GradedWeylDivisibility.blockAct K U F))
    (x' := ⟨_, blockAct_mem_VV sg U (projVV sg F).2⟩) fun y hy => by
      rw [fockB_projVV sg _ hy, fockB_blockAct, fockB_blockAct, fockB_projVV sg _ (blockAct_mem_VV sg _ hy)]
  exact congrArg Subtype.val this
end GlobalTheory.BranchFormula
