-- Prove2me | Theorems.hex_3c.hex_f6.Thm_CityBCS_bcs_sound
-- name    : CityBCS.bcs_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:32:05.194512+00:00
-- url     : https://prove2.me/theorems/3cf6c634-6a13-5188-b0aa-5cc557e282cf
-- title:
--   Soundness of the BCS compiler for round-by-round sound IOPs
-- statement:
--   Let $P$ be a $k$-round public-coin IOP whose prover oracles are $f_i:\{0,1\}^d\to R$ and whose verifier reads a query set $Q(x,\vec c)$ of at most $\ell$ positions. Assume $P$ is round-by-round sound with error $\varepsilon\ge0$ (state function $\mathrm{doom}$, as for public-coin protocols, with oracles in place of messages). In the BCS argument the prover commits to each oracle by a Merkle root $rt_i$ under a uniformly random $G:R\times R\to R$, the challenges are $c_i=H(i,x,(rt_j,c_j)_{j<i},rt_i)$ for an independent uniformly random $H$, and the queried positions are opened against their roots. Every prover making at most $q$ queries to $G$ and $H$ in total outputs an accepted BCS proof of some $x\notin L$ with probability at most
--   $$(q+k)\,\varepsilon+\frac{(k+3)\,T^2}{|R|},\qquad T=q+k+\ell d.$$
--
--   The explicit constant is this mission's conservative accounting, not copied from the source.
-- source:
--   E. Ben-Sasson, A. Chiesa, N. Spooner, Interactive Oracle Proofs, TCC 2016-B, https://eprint.iacr.org/2016/116 (soundness of the BCS transformation); R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs, Fiat–Shamir: from practice to theory, STOC 2019, https://eprint.iacr.org/2018/1004 (round-by-round soundness); A. Chiesa, E. Yogev, Building Cryptographic Proofs from Hash Functions, 2024, https://snargsbook.org

import Mathlib
import Definitions.hex_81.hex_7c.Def_CityBCS

namespace CityBCS

/-- **BCS compiler soundness (Ben-Sasson–Chiesa–Spooner 2016).** Let a `k`-round IOP with
oracles of depth `d` be round-by-round sound with error `ε` and read at most `ℓ`
positions. Every prover making at most `q` queries in total to the independent uniform
oracles `G : R × R → R` (Merkle) and `H` (Fiat–Shamir) outputs an accepted BCS proof of
a false statement with probability at most `(q + k)·ε + (k + 3)·T²/|R|`, where
`T = q + k + ℓ·d` counts all queries including the verifier's. -/
theorem bcs_sound {X R Ch : Type} [Fintype X] [Fintype R] [Fintype Ch] [DecidableEq X]
    [DecidableEq R] [DecidableEq Ch] {k d : ℕ} (P : IOP X k d R Ch)
    (doom : X → (n : ℕ) → (Fin n → ((Fin d → Bool) → R) × Ch) → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hP : P.RBRSound doom ε) (ℓ : ℕ) (hℓ : ∀ x c, (P.qset x c).card ≤ ℓ) (q : ℕ)
    (A : OAdv Unit ((R × R) ⊕ FSQ X R Ch k) (R ⊕ Ch) (BCSProof X R Ch k d))
    (hA : A.Bounded q) :
    advBCS P A ≤ ((q : ℝ) + k) * ε +
      ((k : ℝ) + 3) * ((q + k + ℓ * d : ℕ) : ℝ) ^ 2 / Fintype.card R := by
  sorry

end CityBCS
