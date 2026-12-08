-- Prove2me | Theorems.hex_04.hex_26.Thm_CityPSS_ideal_wins
-- name    : CityPSS.ideal_wins
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.332977+00:00
-- url     : https://prove2.me/theorems/042662b2-f5c7-59f0-ae40-11fa6a1ef93f
-- title:
--   Coron's ideal forger always forges
-- statement:
--   Let $f$ be an automorphism of a finite commutative group $G$ and $m_0,\dots,m_q$ distinct messages. Coron's ideal forger picks a uniform index $i\in\{0,\dots,q\}$, asks $H(m_j)$ for all $j$, asks for FDH signatures on all $m_j$ with $j\ne i$, and, if they all verify, outputs the forgery $(m_i,f^{-1}(H(m_i)))$. It wins the FDH EUF-CMA game (random oracle $H:M\to G$, signatures $f^{-1}(H(m))$) with probability exactly $1$.
-- source:
--   J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062, Section 5 (the ideal forger in the optimality proof for FDH)

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **The ideal forger always forges (Cor02, Section 5).** For distinct messages
`msgs 0, …, msgs q`, Coron's ideal forger (`q` signing and `q + 1` hash queries) wins the
FDH EUF-CMA game with probability `1`. -/
theorem ideal_wins {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {M : Type}
    [Fintype M] [DecidableEq M] (f : G ≃* G) (q : ℕ) (msgs : Fin (q + 1) → M)
    (hm : Function.Injective msgs) :
    advFDH f (idealForger f q msgs) = 1 := by
  sorry

end CityPSS
