-- Prove2me | solution 1 for Formalism.MainNotions.J.card_pf_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:41.894879+00:00
-- url     : https://prove2.me/submissions/ce001470-77e1-4724-8a81-0183bdd47c6a

import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_10.hex_05.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_LogEightBound_ProgTwo
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (Z : ℕ) (hZ : 0 < Z) : (Z.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log Z := by
  have h1 : 2 ^ Z.primeFactors.card ≤ ∏ p ∈ Z.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ Z.primeFactors, p ≤ Z := Nat.le_of_dvd hZ (Nat.prod_primeFactors_dvd Z)
  have h3 : ((2 : ℝ)) ^ Z.primeFactors.card ≤ (Z : ℝ) := by exact_mod_cast le_trans h1 h2
  have h4 := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at h4
end Formalism.MainNotions.J
