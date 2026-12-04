-- Prove2me | solution 1 for GlobalTheory.two_le_rdE_and_arithmeticConditionsS0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:10:00.211482+00:00
-- url     : https://prove2.me/submissions/8b3a27f5-6071-48f9-b000-f2123ee8656b

import Definitions.hex_2a.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ResidEvFree
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoLeRootDiscriminantAndSplitArithmeticCondition
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_88.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_split_clause
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_SG_ResidEvFree_cycSplit_holds
import Theorems.hex_60.hex_d7.Thm_Formalism_L2_SG_ResidEvFree_splitsE_g
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_de.hex_bb.Thm_Formalism_MainNotions_S_discriminant_eq_base_sq
import Theorems.hex_23.hex_ed.Thm_Formalism_MainNotions_S_level_norm_one_mod_conductor
import Theorems.hex_ea.hex_40.Thm_Formalism_MainNotions_S_root_discriminant_ge_two
import Theorems.hex_58.hex_70.Thm_Formalism_MainNotions_S_splitsCompl_of_ncard
import Theorems.hex_20.hex_0b.Thm_Formalism_MainNotions_UnusedSlot33_ramification_two_and_conjugation_at_q_and_d
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ D : D7, 2 ≤ D.host.rdE ∧ ArithmeticConditionsOfDatum D := fun D =>
  ⟨S.root_discriminant_ge_two _ (UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _),
    fun u => S.splitsCompl_of_ncard _ _ (D.mem u).A.T_prime
      (Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.split_clause _ Formalism.L2.SG.ResidEvFree.cycSplit_holds _ (D.mem u).A.T_prime (S.level_norm_one_mod_conductor _ u)).2,
    Formalism.L2.SG.ResidEvFree.splitsE_g _ 0, Formalism.L2.SG.ResidEvFree.splitsE_g _ 1, S.discriminant_eq_base_sq _ (UnusedSlot33.ramification_two_and_conjugation_at_q_and_d _)⟩
end GlobalTheory
