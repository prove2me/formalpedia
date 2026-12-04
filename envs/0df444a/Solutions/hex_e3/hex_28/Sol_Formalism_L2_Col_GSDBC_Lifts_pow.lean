-- Prove2me | solution 1 for Formalism.L2.Col.GSDBC.Lifts.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:36.824055+00:00
-- url     : https://prove2.me/submissions/f079dc8d-b822-49f3-ad4e-2f4bb26e4ae3

import Mathlib
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Theorems.hex_e4.hex_f8.Thm_Formalism_L2_Col_GSDBC_Lifts_mul
import Theorems.hex_f8.hex_b1.Thm_Formalism_L2_Col_GSDBC_Lifts_one
import Theorems.hex_fc.hex_21.Thm_Formalism_L2_Col_GSDBC_Lifts_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
variable {K L : Type} [Field K] [NumberField K] [StarRing K] [Field L] [NumberField L] [StarRing L] {ι : K →+* L}
  {S : GSD K} {S' : GSD L} (b : GSDBC ι S S')
open Formalism.L2.Col.GSDBC
variable {b}
namespace Formalism.L2.Col.GSDBC
namespace Lifts
theorem _root_.solution {A' : Module.End L S'.EqFun} {A : Module.End K S.EqFun} (hA : b.Lifts A' A) (k : ℕ) :
    b.Lifts (A' ^ k) (A ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact Lifts.one
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hA
end Lifts
end Formalism.L2.Col.GSDBC
