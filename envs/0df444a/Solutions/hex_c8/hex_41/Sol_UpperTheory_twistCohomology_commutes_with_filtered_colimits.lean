-- Prove2me | solution 1 for UpperTheory.twistCohomology_commutes_with_filtered_colimits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:50.662548+00:00
-- url     : https://prove2.me/submissions/9c31232f-ee2b-4388-b895-682867443bab

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyFilteredColimitRingsFinitaryStatement
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorIsFinitaryStatement
import Definitions.hex_8e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistRingFunctorPreservesFilteredColimitsStatement
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
import Theorems.hex_c1.hex_54.Thm_GlobalTheory_T_etaleCohomology_filteredColimit_rings_finitary
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_T_etaleSheafOfRingFunctor_isFinitary
import Theorems.hex_ff.hex_65.Thm_GlobalTheory_T_tateTwistRingFunctor_preservesFilteredColimits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory
theorem _root_.solution :
    GlobalTheory.EtC.B1 := by
  intro q J _ _ D c hc n i
  have hF : Finitary (tw q i) := GlobalTheory.T.etaleSheafOfRingFunctor_isFinitary (ZMod q) (twF q i) (GlobalTheory.T.tateTwistRingFunctor_preservesFilteredColimits q i)
  obtain ⟨h1, h2⟩ := GlobalTheory.T.etaleCohomology_filteredColimit_rings_finitary (ZMod q) (tw q i) hF J D c hc n
  exact ⟨fun x _ => h1 x, fun j y _ hy => h2 j y hy⟩
end UpperTheory
