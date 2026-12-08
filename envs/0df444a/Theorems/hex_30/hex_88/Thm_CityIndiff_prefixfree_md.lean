-- Prove2me | Theorems.hex_30.hex_88.Thm_CityIndiff_prefixfree_md
-- name    : CityIndiff.prefixfree_md
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:52.244489+00:00
-- url     : https://prove2.me/theorems/30884314-3c79-5f4c-9ebc-0a162b8adb1c
-- title:
--   Prefix-free Merkle–Damgård is indifferentiable from a random oracle
-- statement:
--   For finite $S,B,M$, $iv\in S$ and a prefix-free padding $\mathrm{pad}:M\to B^*$ with nonempty values, the simulator `mdSim iv pad` makes at most one random-oracle query per invocation, and every distinguisher of total cost $\sigma$ (a construction query $m$ costs $|\mathrm{pad}(m)|$, a primitive query $1$) satisfies
--   $$\mathrm{Adv}^{\mathrm{indiff}}_{\mathrm{MD},\mathrm{mdSim}}(D)\le\frac{\sigma(\sigma+1)}{|S|}.$$
--
--   The constant is this mission's choice: CDMP05 states only $\varepsilon=2^{-n}\ell^2O(q^2)$ (Theorem 3.1) / $2^{-s}\ell^2O(q^2)$ (Theorem 3.3), and BDPV08 gives $N(N+1)/2^{c+1}$.
-- source:
--   J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (Theorem 3.1)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Prefix-free MD is indifferentiable from a random oracle (CDMP05).** For a
prefix-free padding with nonempty paddings, the fixed simulator `mdSim iv pad` makes at
most one random-oracle query per invocation, and every distinguisher of total cost
`σ` (construction query `m` costs `|pad m|`, primitive query `1`) has advantage at most
`σ(σ+1)/|S|`. -/
theorem CityIndiff.prefixfree_md {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (hpf : PrefixFree pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log q, ((mdSim iv pad).step ρ log q).depthLE 1) ∧
    ∀ (σ : ℕ) (D : Dist (S × B) S M S), D.costLE (mdCost pad) σ →
      advIndiff (mdC iv pad) (mdSim iv pad) D ≤ (σ * (σ + 1) : ℝ) / Fintype.card S := by sorry
