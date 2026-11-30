-- Prove2me | solution 1 for UpperTheory.InertGen.ordCompl_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:48.755925+00:00
-- url     : https://prove2.me/submissions/ee5b570c-0556-4537-b649-cc83eafed488

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1b.hex_94.Thm_Formalism_HC_HostRaw_coprime_QSd_q
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {R : Ranks} (H : Host R)
namespace UpperTheory.InertGen
theorem _root_.solution : ordCompl[H.q] H.condN = H.QS * H.d := by
  have hq := H.q_prime
  have hnd : ¬ H.q ∣ H.QS * H.d := by
    intro hd
    have h1 : H.q ∣ Nat.gcd (H.QS * H.d) H.q := Nat.dvd_gcd hd dvd_rfl
    rw [H.coprime_QSd_q.gcd_eq_one] at h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
  have hc : H.condN = (H.QS * H.d) * H.q := by
    unfold Formalism.HC.HostRaw.condN
    ring
  rw [hc, Nat.ordCompl_mul, Nat.factorization_eq_zero_of_not_dvd hnd, hq.factorization_self]
  simp [hq.pos]
end UpperTheory.InertGen
