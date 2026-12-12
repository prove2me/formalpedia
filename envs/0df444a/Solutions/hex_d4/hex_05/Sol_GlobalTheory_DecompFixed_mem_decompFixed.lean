-- Prove2me | solution 1 for GlobalTheory.DecompFixed.mem_decompFixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:53.763429+00:00
-- url     : https://prove2.me/submissions/572d797b-5df4-4f57-8dec-837787ac4203

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_02.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxIntegralClosure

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
theorem _root_.solution {q : Ideal B} {x : B} :
    x ∈ decompFixed A G q ↔ ∀ g : G, g • q = q → g • x = x := Iff.rfl
end GlobalTheory.DecompFixed
