-- Prove2me | solution 1 for GlobalTheory.T.sheafCohomologyClass_subsingleton_of_acyclic_boundedBelow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T23:34:40.694829+00:00
-- url     : https://prove2.me/submissions/f332e286-ded9-43b2-9ce3-2023f7dfebfd

import Mathlib
import Definitions.hex_8e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyClassSubsingletonOfAcyclicBounded
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_45.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequenceStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_52.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyClassSubsingletonOfAcyclicBoundedStatement
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_EtC_subsingleton_cohomologyClass_sgl_of_acyclic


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (G : Shv R) (M : Cx R) (a : ℤ) [M.IsStrictlyGE a], M.Acyclic → (∀ t i : ℤ, 0 < i → Subsingleton (CohomologyClass (sgl G) (res R (M.X t)) i)) → ∀ n : ℤ, Subsingleton (CohomologyClass (sgl G) M n) := by
  first | (exact @GlobalTheory.EtC.subsingleton_cohomologyClass_sgl_of_acyclic) | (exact GlobalTheory.EtC.subsingleton_cohomologyClass_sgl_of_acyclic) | (intros; apply GlobalTheory.EtC.subsingleton_cohomologyClass_sgl_of_acyclic  <;> assumption)
end _root_.GlobalTheory.T
