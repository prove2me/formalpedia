-- Prove2me | Theorems.hex_27.hex_e7.Thm_CityIndiff_chop_md
-- name    : CityIndiff.chop_md
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.792352+00:00
-- url     : https://prove2.me/theorems/27e7241d-0144-53f4-95b5-9f680875f96f
-- title:
--   chop-MD is indifferentiable from a random oracle
-- statement:
--   For finite $Z,T,B,M$, $iv\in Z\times T$ and an injective padding $\mathrm{pad}:M\to B^*$ with nonempty values, the simulator `chopSim iv pad` makes at most one random-oracle query per invocation, and every distinguisher of total cost $\sigma$ (a construction query $m$ costs $|\mathrm{pad}(m)|$, a primitive query $1$) satisfies
--   $$\mathrm{Adv}^{\mathrm{indiff}}_{\mathrm{chopMD},\mathrm{chopSim}}(D)\le\frac{\sigma(\sigma+1)}{|T|}.$$
--
--   The constant is this mission's choice: CDMP05 states only $\varepsilon=2^{-n}\ell^2O(q^2)$ (Theorem 3.1) / $2^{-s}\ell^2O(q^2)$ (Theorem 3.3), and BDPV08 gives $N(N+1)/2^{c+1}$.
-- source:
--   J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (Theorem 3.3)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **chop-MD is indifferentiable from a random oracle (CDMP05).** With state `Z × T`,
output the `Z`-part, and any injective padding with nonempty paddings, the fixed simulator
`chopSim iv pad` makes at most one random-oracle query per invocation, and every
distinguisher of total cost `σ` has advantage at most `σ(σ+1)/|T|`. -/
theorem CityIndiff.chop_md {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (hinj : Function.Injective pad) (hne : ∀ m, pad m ≠ []) :
    (∀ ρ log q, ((chopSim iv pad).step ρ log q).depthLE 1) ∧
    ∀ (σ : ℕ) (D : Dist ((Z × T) × B) (Z × T) M Z), D.costLE (mdCost pad) σ →
      advIndiff (chopC iv pad) (chopSim iv pad) D ≤ (σ * (σ + 1) : ℝ) / Fintype.card T := by sorry
