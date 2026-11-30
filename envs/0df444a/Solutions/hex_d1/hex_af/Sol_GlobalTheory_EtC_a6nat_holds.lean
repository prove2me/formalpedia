-- Prove2me | solution 1 for GlobalTheory.EtC.a6nat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:06:44.818349+00:00
-- url     : https://prove2.me/submissions/bad456dd-c156-48bc-a0b3-20fa39e21637

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernClassTateTwistCocycleUniqueNaturalAddiStatement
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupHypercohomologyPullbackStatement
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpecStatement
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Theorems.hex_56.hex_5e.Thm_GlobalTheory_T_cup_hypercohomologyPullback
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_T_firstChernClassTateTwist_cocycle_unique_natural_additive
import Theorems.hex_8e.hex_fa.Thm_GlobalTheory_T_kummerClassOfUnit_cocycle_natural_additive
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_T_tateTwistUnitClass_rootClass_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution : GlobalTheory.EtC.DivisorNaturality := by
  intro q _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E E' f n m i j a b
    exact GlobalTheory.T.cup_hypercohomologyPullback (ZMod q) (twPair q i j) f rfl a b
  · intro E E' f h
    exact (GlobalTheory.T.tateTwistUnitClass_rootClass_spec q).2.2.1 f h
  · intro E E' f L h
    exact (GlobalTheory.T.firstChernClassTateTwist_cocycle_unique_natural_additive q).2.1 f L h
  · intro Y X f u h
    exact (GlobalTheory.T.kummerClassOfUnit_cocycle_natural_additive q).2.1 f u h
end GlobalTheory.EtC
