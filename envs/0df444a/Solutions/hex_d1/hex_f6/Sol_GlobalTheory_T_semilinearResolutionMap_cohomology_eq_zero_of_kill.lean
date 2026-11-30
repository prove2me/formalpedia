-- Prove2me | solution 1 for GlobalTheory.T.semilinearResolutionMap_cohomology_eq_zero_of_kill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T01:39:11.769331+00:00
-- url     : https://prove2.me/submissions/5e28dca1-f355-47cd-ac47-5dd2544e853b

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKill
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
import Definitions.hex_65.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearResolutionMapCohomologyEqZeroOfKillStatement
import Theorems.hex_9b.hex_e4.Thm_GlobalTheory_EtC_semiMap_op_eq_zero_of_kill


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S R : Type) [CommRing S] [CommRing R] (F : Shv S) (G : Shv R) (δ : SemiMap (res S F) (res R G)), (∀ (U : Scheme.{0}) (a : Sec F U), δ.app U 0 (Sec.map (resι S F) a) = 0) → ∀ (E : Spc) (n : ℤ) (x : H S E F n), δ.op.app E n x = 0 := by
  first
  | exact @GlobalTheory.EtC.semiMap_op_eq_zero_of_kill
  | exact GlobalTheory.EtC.semiMap_op_eq_zero_of_kill
  | (intros; apply GlobalTheory.EtC.semiMap_op_eq_zero_of_kill <;> assumption)
end _root_.GlobalTheory.T
