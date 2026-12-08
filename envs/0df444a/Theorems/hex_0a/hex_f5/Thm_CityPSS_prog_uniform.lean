-- Prove2me | Theorems.hex_0a.hex_f5.Thm_CityPSS_prog_uniform
-- name    : CityPSS.prog_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.196477+00:00
-- url     : https://prove2.me/theorems/0af5322b-048c-535a-8f8e-ccfb338e0f60
-- title:
--   Programming the random oracle preserves uniformity
-- statement:
--   Let $G$ be a finite commutative group, $f$ an automorphism of $G$, $P$ a finite set, $y\in G$ and $c:P\to\{0,1\}$. For uniform $s:P\to G$ define the programmed oracle
--   $$H_s(p)=\begin{cases}y\cdot f(s(p))&\text{if }c(p)=1,\\ f(s(p))&\text{otherwise.}\end{cases}$$
--   Then $H_s$ is a uniformly random function $P\to G$: for every event $E$ on functions $P\to G$, $\Pr_s[E(H_s)]=\Pr_H[E(H)]$ with $H$ uniform.
-- source:
--   Standard simulation step in M. Bellare, P. Rogaway, The exact security of digital signatures: how to sign with RSA and Rabin, EUROCRYPT 1996, https://doi.org/10.1007/3-540-68339-9_34 (full version: https://cseweb.ucsd.edu/~mihir/papers/exactsigs.html); J.-S. Coron, Optimal security proofs for PSS and other signature schemes, EUROCRYPT 2002, https://eprint.iacr.org/2001/062; J. Katz, N. Wang, Efficiency improvements for signature schemes with tight security reductions, ACM CCS 2003, https://doi.org/10.1145/948109.948132 (folklore)

import Mathlib
import Definitions.hex_49.hex_03.Def_CityPSS

namespace CityPSS

/-- **Programming the random oracle (shared simulation lemma).** For a group automorphism
`f`, any `y` and any pattern `c : P → Bool`, programming `H(p) = y * f(s p)` where
`c p` holds and `H(p) = f(s p)` elsewhere, with `s : P → G` uniform, yields a uniformly
random function `H : P → G`: every event has the same probability. -/
theorem prog_uniform {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {P : Type}
    [Fintype P] [DecidableEq P] (f : G ≃* G) (y : G) (c : P → Bool) (E : (P → G) → Prop) :
    prob (fun s : P → G => E (fun p => if c p then y * f (s p) else f (s p))) = prob E := by
  sorry

end CityPSS
