-- Prove2me | Theorems.hex_26.hex_de.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_profile
-- name    : CorrelatedAuctionComplexity.Main.MemL.decode_profile
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:50.336095+00:00
-- url     : https://prove2.me/theorems/26de9f9b-eed9-4f98-a5e5-7d6631a9a456
-- title:
--   Encoding a coordinate vector gives a decodable profile
-- statement:
--   Let $s$ encode a well-formed DFPA $A$ and let $\sigma$ be a rational vector with one coordinate for each pair (clone $(i,v)$, bid $b$), ordered by bidder, type and bid. Then the concatenated rational codes of $\sigma$ decode, as a profile of $A$, to the profile $\beta$ with $\beta_i(v)(b)=\sigma_{(i,v),b}$.
--
--   It guarantees that the answer produced by the reduction is a well-formed profile encoding.
--
--   **Formalization Note** The list-level objects are those of the definition `CorrelatedAuctionComplexity_Main_MemL`; a DFPA instance is read from the packed natural-number list `nsOf s` of its binary encoding $s$.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 3.1 (encoding of strategy profiles)

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL

theorem decode_profile (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1) (σ : List ℚ)
    (hlen : σ.length = dimL (nsOf s)) :
    decodeDProfile A (pack (σ.flatMap ratCode)) = some (pOfL A σ) := by sorry

end CorrelatedAuctionComplexity.Main.MemL
