-- Prove2me | solution 3 for Formalism.GradedWeylDivisibility.LFocks_sub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:58.803675+00:00
-- url     : https://prove2.me/submissions/a7746a44-a756-4281-8ca8-7e5907930da1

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sub; first | rfl | ring | abel | norm_num | simp_all | grind)
