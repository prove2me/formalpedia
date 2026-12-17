-- Prove2me | solution 1 for GlobalTheory.DecompFixed.mem_satIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:49.168221+00:00
-- url     : https://prove2.me/submissions/2d77057a-c798-4669-87fa-8beea88a56b1

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DecompFixed
open Pointwise
variable (A : Type) {B : Type} [CommRing A] [CommRing B] [Algebra A B] (G : Type) [Group G]
  [MulSemiringAction G B] [SMulCommClass G A B]
namespace GlobalTheory.DecompFixed
theorem _root_.solution {q : Ideal B} [q.IsPrime] {J : Ideal (decompFixed A G q)}
    {y : decompFixed A G q} :
    y ∈ satIdeal A G q J ↔ ∃ b : decompFixed A G q, (b : B) ∉ q ∧ b * y ∈ J := Iff.rfl
end GlobalTheory.DecompFixed
