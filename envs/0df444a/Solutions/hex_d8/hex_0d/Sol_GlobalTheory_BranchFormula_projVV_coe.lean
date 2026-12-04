-- Prove2me | solution 1 for GlobalTheory.BranchFormula.projVV_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:17:02.791976+00:00
-- url     : https://prove2.me/submissions/ad9d23a1-11c7-4979-8d72-c73f86374b7c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Theorems.hex_90.hex_07.Thm_GlobalTheory_BranchFormula_eq_of_fockB
import Theorems.hex_41.hex_9c.Thm_GlobalTheory_BranchFormula_fockB_projVV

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
theorem _root_.solution (sg : ι → DomWeight n) (x : VV K sg) : projVV sg (x : Pol K ι n) = x :=
  eq_of_fockB sg fun _ hy => fockB_projVV sg _ hy
end GlobalTheory.BranchFormula
