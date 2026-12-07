-- Prove2me | solution 2 for Formalism.L2.DIV.sd_fockB_rat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:08.855994+00:00
-- url     : https://prove2.me/submissions/d9a7535b-6ba1-4f92-934f-8e2cc8523cbc

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {n : ℕ} (ν : Fin n → ℕ)
theorem solution {σ : Type} (f g : MvPolynomial σ ℚ) : fockB f g = Formalism.GradedWeylDivisibility.fockQ f g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
