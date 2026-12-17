-- Prove2me | solution 1 for GlobalTheory.FlagRankTwo.gs_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:09:41.864491+00:00
-- url     : https://prove2.me/submissions/3700cb03-6168-4022-88a1-4cde9ba9ade5

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.FlagRankTwo
namespace GlobalTheory.FlagRankTwo
theorem _root_.solution {S : Type*} [CommRing S] (k : ℕ) (x y : S) : gs k x y * (x - y) = x ^ k - y ^ k :=
  geom_sum₂_mul x y k
end GlobalTheory.FlagRankTwo
