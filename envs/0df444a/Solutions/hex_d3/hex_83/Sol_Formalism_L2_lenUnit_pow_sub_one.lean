-- Prove2me | solution 1 for Formalism.L2.lenUnit_pow_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:13:53.960722+00:00
-- url     : https://prove2.me/submissions/6e8fc60d-5793-4d67-bbd0-4dbe19391a2f

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_80.hex_1a.Thm_Formalism_L2_span_pow_sub_one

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
namespace Formalism.L2
theorem _root_.solution {O : Type} [CommRing O] (l : ℕ) (ζ : O) (n a : ℕ) (hn : ζ ^ n = 1)
    (ha : Nat.Coprime a n) :
    lenUnit (O := O) l (O ⧸ Ideal.span {ζ ^ a - 1}) = lenUnit (O := O) l (O ⧸ Ideal.span {ζ - 1}) := by
  rw [span_pow_sub_one ζ n a hn ha]
end Formalism.L2
