-- Prove2me | solution 1 for GlobalTheory.BranchFormula.fockB_blockAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:40:01.673097+00:00
-- url     : https://prove2.me/submissions/11cf9e78-9017-4538-b1fe-89ec37746158

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Theorems.hex_8e.hex_b7.Thm_Formalism_L2_DIV_fockSAdj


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
omit [CharZero K]
namespace GlobalTheory.BranchFormula
theorem _root_.solution (U : ι → Matrix (Fin n) (Fin n) K) (F F' : Pol K ι n) :
    fockB (Formalism.GradedWeylDivisibility.blockAct K U F) F' = fockB F (Formalism.GradedWeylDivisibility.blockAct K (fun τ => (U τ).transpose) F') :=
  @fockSAdj K _ starRingOfComm ι _ n U F F'
end GlobalTheory.BranchFormula
