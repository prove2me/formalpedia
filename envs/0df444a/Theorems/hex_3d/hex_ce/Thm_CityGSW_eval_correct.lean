-- Prove2me | Theorems.hex_3d.hex_ce.Thm_CityGSW_eval_correct
-- name    : CityGSW.eval_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:05.638732+00:00
-- url     : https://prove2.me/theorems/3dce4c57-38ed-5276-8744-71495c9a25fc
-- title:
--   Correctness of homomorphic evaluation of depth-$L$ NAND circuits in GSW
-- statement:
--   Let $k\ge1$, $q=2^k$, $n,m\ge0$, $N=(n+1)k$. Let $M\in\mathbb{Z}_q^{m\times n}$, $s\in\mathbb{Z}_q^n$, $e\in\mathbb{Z}_q^m$ with $|e_j|\le B$ for all $j$ (centred absolute value), let $A$ be the public key with rows $M^{\mathsf T}$ and last row $Ms+e$, and $t=(-s,1)$. Let $c$ be a NAND formula of depth $L$ over wires $V$ with $$4\,(N+1)^{L}\,m\,B<q.$$ Then for every input $x:V\to\{0,1\}$ and all encryption coins $R_v\in\{0,1\}^{m\times N}$, evaluating $c$ gate by gate with $\mathrm{NAND}(C,C')=G-C\,G^{-1}(C')$ on the ciphertexts $AR_v+x_vG$ and decrypting with $t$ (threshold on coordinate $(\ast,k-1)$ of $t^{\mathsf T}C$) returns $c(x)$.
-- source:
--   cf. C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340 (correctness of the leveled scheme); D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501 (gadget matrix) (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_1b.hex_5d.Def_CityGSW

namespace CityGSW

open Matrix

/-- **Correctness of homomorphic evaluation** (cf. Gentry–Sahai–Waters 2013): let
`pk = pkMat M (M s + e)` with every `|e_j| ≤ B`, and `N = (n + 1) · k`. For every NAND circuit
`c` of depth `L` with `4 · (N + 1)^L · m · B < q = 2^k`, every input `x` and all encryption
coins, evaluating `c` on fresh encryptions of the bits of `x` and decrypting with
`t = (−s, 1)` returns `c(x)`. -/
theorem eval_correct {k n m : ℕ} (hk : 0 < k) {V : Type}
    (M : Matrix (Fin m) (Fin n) (Zq k)) (s : Fin n → Zq k) (e : Fin m → Zq k) (B : ℕ)
    (he : ∀ j, absZ (e j) ≤ B) (c : Circ V) (x : V → Bool) (R : V → EC k n m)
    (hq : 4 * (((n + 1) * k + 1) ^ c.depth * (m * B)) < 2 ^ k) :
    decBit hk (skVec s) (Sum.inr ())
        (c.evalCT fun v => enc (pkMat M (M *ᵥ s + e)) (bitq k (x v)) (R v)) = c.eval x := by
  sorry

end CityGSW
