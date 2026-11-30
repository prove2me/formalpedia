-- Prove2me | Theorems.hex_09.hex_07.Thm_CorrelatedAuctionComplexity_Main_MemL_valid_check
-- name    : CorrelatedAuctionComplexity.Main.MemL.valid_check
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:27.667928+00:00
-- url     : https://prove2.me/theorems/09073a00-534f-59a7-be91-f32f5e5776c9
-- title:
--   Validity of DFPA instances is decidable in polynomial time
-- statement:
--   There is a polynomial-time Boolean function on bit strings which accepts $s$ exactly when $s$ is the canonical encoding of a well-formed DFPA: at least one bidder, $0\in B$, bids and values in $[0,1]$, pairwise distinct value vectors with positive masses summing to $1$.
--
--   It is the syntactic part of both the validity test and the answer checker of the search problem.
-- source:
--   Chen, Chen, Cui, Pires, Stockwell, On the Complexity of Mixed Equilibria in First-Price Auctions with Correlated Priors, arXiv:2610.07858v1, Section 3.1 (input encoding of DFPA instances)

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec

set_option autoImplicit false

namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM

theorem valid_check : ∃ vchk : List Bool → Bool, ComputableInPolyTime vchk encBits encBool ∧
    ∀ s, vchk s = true ↔ ∃ (n : ℕ) (A : DFPA (Fin n)), decodeD s = some ⟨n, A⟩ ∧ A.WellFormed 1 := by sorry

end CorrelatedAuctionComplexity.Main.MemL
