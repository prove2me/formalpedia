-- Prove2me | solution 1 for UpperTheory.V.Af.cuspMultOneGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:45:35.269588+00:00
-- url     : https://prove2.me/submissions/206fbf04-ccb8-491a-8435-a755af1cd9a3

import Definitions.hex_bc.hex_83.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CuspidalMultiplicityOne_80fc95ebdfa5d9f7
import Definitions.hex_33.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasSatGLLocRep
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_FormsFiniteGL
import Definitions.hex_0c.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_StrongMultiplicityOne_Strong
import Definitions.hex_22.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PMultC
import Theorems.hex_a7.hex_e8.Thm_GlobalTheory_CuspRep_AeFix_eventually_mem_fixed
import Theorems.hex_4d.hex_0e.Thm_GlobalTheory_CuspRep_UnrSat_exists_hasSatGL_locRep
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_b4.hex_b3.Thm_UpperTheory_V_Af_formsFiniteGL
import Theorems.hex_72.hex_45.Thm_UpperTheory_V_Af_strongMultOneC
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.Af
theorem _root_.solution :
    GlobalTheory.Published.CuspidalMultiplicityOne := by
  intro E _ _ _ a π π' h
  have hi : π.Iso π' := Quotient.exact h
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  refine UpperTheory.V.Af.strongMultOneC E a π π' ?_
  filter_upwards [GlobalTheory.CuspRep.AeFix.eventually_mem_fixed E a π ⟨φ, hφ⟩] with w hw
  obtain ⟨B, hB⟩ := GlobalTheory.CuspRep.UnrSat.exists_hasSatGL_locRep UpperTheory.V.Af.formsFiniteGL E a π w
    ((Submodule.ne_bot_iff _).2 ⟨_, hw, fun e => h0 (congrArg Subtype.val e)⟩)
  exact ⟨B, hB, hi.hasSatGL hB⟩
end UpperTheory.V.Af
