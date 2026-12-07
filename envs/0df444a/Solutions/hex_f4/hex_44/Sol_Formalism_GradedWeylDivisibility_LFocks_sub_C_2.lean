-- Prove2me | solution 2 for Formalism.GradedWeylDivisibility.LFocks_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:31.245684+00:00
-- url     : https://prove2.me/submissions/1d0998db-7956-4a24-a901-506124e70e0a

import Definitions.hex_6e.hex_60.Def_Formalism_GradedWeylDivisibility_StatementA
import Definitions.hex_0b.hex_30.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ProdFactorialSupportSubSingle
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.REAL
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
variable {σ : Type*} [Fintype σ]
theorem solution (U : Matrix σ σ ℂ) (a : ℂ) :
    sub U (C a) = C a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
