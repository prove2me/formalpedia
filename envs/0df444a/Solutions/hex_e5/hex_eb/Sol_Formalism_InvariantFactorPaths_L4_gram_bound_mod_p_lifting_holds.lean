-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.gram_bound_mod_p_lifting_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:01:05.129068+00:00
-- url     : https://prove2.me/submissions/1606943f-6084-4332-a8cb-b738d89fa017

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_f8.hex_e8.Thm_Formalism_InvariantFactorPaths_L4_setLast_deg_last
import Theorems.hex_84.hex_25.Thm_Formalism_InvariantFactorPaths_L4_setLast_setLast
import Theorems.hex_80.hex_12.Thm_Formalism_InvariantFactorPaths_L4_shiftLastLetterThresholds_add
import Theorems.hex_a6.hex_f1.Thm_Formalism_InvariantFactorPaths_L4_divModP_zero
import Theorems.hex_f1.hex_d1.Thm_Formalism_InvariantFactorPaths_L4_divided_power_mod_p_of
import Theorems.hex_4b.hex_c6.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_of_restriction_of_proj
import Theorems.hex_1b.hex_23.Thm_Formalism_InvariantFactorPaths_L4_highest_vector_projection
import Theorems.hex_ae.hex_be.Thm_Formalism_InvariantFactorPaths_L4_omega_injective_holds
import Theorems.hex_8f.hex_97.Thm_Formalism_InvariantFactorPaths_L4_resOntoKThm_of
import Theorems.hex_4b.hex_2a.Thm_Formalism_InvariantFactorPaths_L4_restriction_saturation_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution : GramBoundOfModPLifting := by
  intro p _ K r _ LLw q J M ρ e1 κ hr hρ hv hPE hL hκ
  refine gram_bound_of_restriction_of_proj highest_vector_projection p K r LLw J M ρ e1 κ hr hρ hv hPE ?_ hκ
  intro e he
  refine restriction_saturation_holds p K r _ J _ ρ
    (resOntoKThm_of omega_injective_holds p K r _ J _ ρ e1 hr hρ hv (hPE _ (Nat.sub_le _ _)).1) ?_
  by_cases h : e < LLw.deg (Fin.last K)
  · apply divided_power_mod_p_of p K r (setLast LLw (LLw.deg (Fin.last K) - e)) J (shiftLastLetterThresholds K J M e) ρ hv
    have h1 := hL (e + 1) (by omega) h
    rw [setLast_setLast, setLast_deg_last, shiftLastLetterThresholds_add, Nat.sub_sub]
    exact h1
  · apply divModP_zero
    rw [setLast_deg_last]
    omega
end Formalism.InvariantFactorPaths.L4
