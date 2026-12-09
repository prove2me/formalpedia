-- Prove2me | Theorems.hex_04.hex_df.Thm_DynBrooks_adaptive_coin_routing
-- name    : DynBrooks.adaptive_coin_routing
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T12:28:14.553996+00:00
-- url     : https://prove2.me/theorems/04dfa52a-e354-5f72-94af-09fe66b0bde6
-- title:
--   Fresh adaptive reads preserve the random-word tape law
-- statement:
--   Let $f$ choose each address from the words already read, and suppose that on every chronological tape it requests each address at most once. Reading an independent uniform word bank in this order produces a chronological tape with the same product law. Decoding the chronological answers into their requested addresses and rereading them reproduces the original chronology on every tape.
--
--   If almost every virtual bank leads to a read of every address, filling the address-indexed bank from a uniform chronological tape likewise reproduces the product law:
--   $$\operatorname{unpack}_{f*}\mu_w=\mu_w.$$
--   The all-tapes identity is useful for completed query answers, whereas the almost-sure coverage hypothesis suffices for the distributional conclusion. This is a general probability lemma for the random-word implementation of the two-copy simulation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), proof of Lemma 3.4. Auxiliary coupling derived from product measure for the DynBrooks coin instruction. Mathlib at 0df444a, Mathlib/Probability/ProductMeasure.lean (infinitePi_map_restrict and eq_infinitePi) and Mathlib/Probability/Independence/InfinitePi.lean (map_infinitePi_infinitePi_of_inj).

import Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting

namespace DynBrooks

theorem adaptive_coin_routing (w : ℕ) (f : CoinRoute w)
    (fresh : ∀ ω, Function.Injective (routeAddr f ω)) :
    MeasureTheory.MeasurePreserving (routedRead f) (coinMeasure w) (coinMeasure w) ∧
    (∀ ω, routedRead f (unpackTape f ω) = ω) ∧
    ((∀ᵐ v ∂(coinMeasure w), Function.Surjective (routeAddr f (routedRead f v))) →
      MeasureTheory.MeasurePreserving (unpackTape f) (coinMeasure w) (coinMeasure w)) := by sorry

end DynBrooks
