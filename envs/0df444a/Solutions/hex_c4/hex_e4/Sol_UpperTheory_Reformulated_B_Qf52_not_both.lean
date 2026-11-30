-- Prove2me | solution 1 for UpperTheory.Reformulated.B.Qf52.not_both
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:44:11.461671+00:00
-- url     : https://prove2.me/submissions/b0041b13-736c-4391-bc17-cb659ab6aa11

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_05.hex_a0.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ConjEMemHostFIff
import Definitions.hex_d3.hex_78.Def_Formalism_LocalRingCardinality_Params
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_b3.hex_c9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.Qf52
theorem _root_.solution :
    ∀ (D : Formalism.BasicNotions.D7) (p : Formalism.MainNotions.S.LocalSplitGroups.PlF D),
    (↑(D.host.g (0 : Fin (2 : ℕ))) : NumberField.RingOfIntegers ↥D.host.F) ∈ p.asIdeal →
      (↑(D.host.g (1 : Fin (2 : ℕ))) : NumberField.RingOfIntegers ↥D.host.F) ∈ p.asIdeal →
        False := by
  intro D p h0 h1
  have hc : Nat.Coprime (D.host.g 0) (D.host.g 1) :=
    (Nat.coprime_primes (D.host.g_prime 0) (D.host.g_prime 1)).2 D.host.g_ne
  obtain ⟨a, b, hab⟩ : IsCoprime
      (D.host.g 0 : NumberField.RingOfIntegers ↥D.host.F) (D.host.g 1) := hc.cast
  apply p.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left a h0) (p.asIdeal.mul_mem_left b h1)
end UpperTheory.Reformulated.B.Qf52
