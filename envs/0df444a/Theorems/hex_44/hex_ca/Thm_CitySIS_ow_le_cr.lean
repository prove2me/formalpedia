-- Prove2me | Theorems.hex_44.hex_ca.Thm_CitySIS_ow_le_cr
-- name    : CitySIS.ow_le_cr
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:48.910261+00:00
-- url     : https://prove2.me/theorems/44ca7e2e-ffea-5dde-81cf-54d891823d17
-- title:
--   One-wayness of Ajtai's function from collision resistance
-- statement:
--   Setting: $q \ge 1$ is any modulus, $A$ is uniform in $\mathbb{Z}_q^{n \times \iota}$ with $m = |\iota|$, $f_A(x) = Ax \bmod q$ on $x \in \{0,1\}^\iota$, and adversaries are arbitrary functions of their inputs and of a uniform coin from a finite set. For every inverter $I$, let $\mathsf{owRed}(I)$ sample $x \in \{0,1\}^\iota$ uniformly, run $I$ on $(A, Ax)$ to get $x'$, and output $(x, x')$. Then $$\mathsf{Adv}^{\mathrm{ow}}(I) \le \mathsf{Adv}^{\mathrm{cr}}(\mathsf{owRed}(I)) + \frac{q^n}{2^m},$$ where $\mathsf{Adv}^{\mathrm{ow}}(I)$ is the probability, over uniform $A$ and $x$, that $I(\omega, A, Ax)$ is some preimage of $Ax$.
-- source:
--   Folklore (a compressing collision-resistant function is one-way), applied to Ajtai's function; see O. Goldreich, S. Goldwasser, S. Halevi, Collision-free hashing from lattice problems, 1996, https://eprint.iacr.org/1996/009; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_cc.hex_05.Def_CitySIS

namespace CitySIS

/-- **One-wayness of Ajtai's function from collision resistance and compression.** For every
inverter `I`, the fixed collision finder `owRed I` (sample `x`, run `I` on `(A, A x)`, output
`(x, x')`) satisfies `Adv_OW(I) ≤ Adv_CR(owRed I) + q ^ n / 2 ^ |ι|`. -/
theorem ow_le_cr {q n : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : OWAdv q n ι) :
    advOW I ≤ advCR (owRed I) + (q : ℝ) ^ n / 2 ^ Fintype.card ι := by
  sorry

end CitySIS
