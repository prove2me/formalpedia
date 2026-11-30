-- Prove2me | solution 1 for Formalism.L2.s0_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:43:19.823704+00:00
-- url     : https://prove2.me/submissions/f0a38306-fe87-45d1-8632-66f3ffb6b20e

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
variable (D : D7)
namespace Formalism.L2
theorem _root_.solution (i : D.nd.Loc) : D.nd.s0 i = max 1 (D.host.QS.factorization (D.nd.l i)) := by
  by_cases h : D.nd.l i = 2
  · have h1 : 1 ≤ D.host.QS.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization D.host.QS_pos.ne').1
        ((dvd_pow_self 2 (Nat.succ_ne_zero _)).trans D.host.tower_dvd)
    rw [D.nd.restNLevelExponent_of_two i h, h, max_eq_right h1]
  · exact D.nd.restNLevelExponent_of_odd i h
end Formalism.L2
