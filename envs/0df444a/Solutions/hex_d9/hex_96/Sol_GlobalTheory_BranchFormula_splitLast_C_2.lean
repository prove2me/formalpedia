-- Prove2me | solution 2 for GlobalTheory.BranchFormula.splitLast_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:45:07.470436+00:00
-- url     : https://prove2.me/submissions/bbfa10b2-39b4-4a8f-b310-6b4c5b05898a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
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
theorem solution (c : K) : splitLast K ι hN (C c : Pol K ι N) = C (C c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
