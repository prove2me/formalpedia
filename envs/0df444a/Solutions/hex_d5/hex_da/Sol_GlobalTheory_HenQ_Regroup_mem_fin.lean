-- Prove2me | solution 1 for GlobalTheory.HenQ.Regroup.mem_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:07:05.078378+00:00
-- url     : https://prove2.me/submissions/26dbbe14-edbd-42ac-ba12-3d43be6a8e65

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField
namespace GlobalTheory.HenQ.Regroup
namespace _root_.GlobalTheory.HenQ.Regroup
theorem _root_.solution (E : Type) [Field E] [NumberField E]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)) :
    v.asIdeal ∈
      IsDedekindDomain.primesOverFinset
        (IsDedekindDomain.HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).asIdeal
        (NumberField.RingOfIntegers E) := by
  haveI := (HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).isMaximal
  rw [IsDedekindDomain.mem_primesOverFinset_iff
    (HeightOneSpectrum.under (NumberField.RingOfIntegers ℚ) v).ne_bot,
    HeightOneSpectrum.under_asIdeal]
  exact ⟨v.isPrime, inferInstance⟩
end _root_.GlobalTheory.HenQ.Regroup
end GlobalTheory.HenQ.Regroup
