-- Prove2me | Theorems.hex_48.hex_9b.Thm_NoisyStorageOT_protocol1_correct
-- name    : NoisyStorageOT.protocol1_correct
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:00.497201+00:00
-- url     : https://prove2.me/theorems/489bf73d-9c2c-5918-8899-f036d0524e95
-- title:
--   Sec. II.A (i) (corrected: probability one): correctness of Protocol 1 — honest Bob outputs $S_C$
-- statement:
--   In Protocol 1 with both parties honest, fix Alice's string $x\in\{0,1\}^n$, her bases $\theta\in\{+,\times\}^n$, Bob's choice $c\in\{+,\times\}$ and the hash function $f=F_c$. Bob measures every qubit in basis $c$ and gets $x'$ with probability $\prod_i\mathrm{Tr}(\sigma_{x'_i,c}\sigma_{x_i,\theta_i})$. With probability one his output $f(x'|_{I_c})$ equals Alice's $S_c=f(x|_{I_c})$ (zero-padded restrictions):
--   $$\sum_{x'}\Pr[x'\,|\,x,\theta,c]\cdot\mathbf 1[f(x'|_{I_c})=f(x|_{I_c})]=1.$$
--
--   Differences from the source:
--   - correction: "(except with negligible probability $2^{-n}$ the set $I_C$ is non-empty)" → Bob obtains $S_C$ with probability one; reason: 'non-empty' is a typo for 'empty'; with the zero padding of footnote [40] an empty $I_C$ is harmless ($S_C=f(0^n)$ on both sides), so the error probability is $0\le2^{-n}$
--   - generalization: $F_C$ drawn uniformly from the two-universal class $\mathcal F$, $X,\Theta$ uniform → every function $f$, every $x$, $\theta$, $c$; reason: correctness holds pointwise; averaging over $f\in\mathcal F$, $x$, $\theta$ gives the protocol's statement
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. II.A (i), correctness of Protocol 1 (p. 4)

import Mathlib
import Definitions.hex_6d.hex_d1.Def_NoisyStorageOT_TwoUniversal
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_d4.hex_9f.Def_NoisyStorageOT_Protocol1

/-!
# NoisyStorageOT.protocol1_correct

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. II.A (i), correctness of Protocol 1 (p. 4).

"(i) correctness: It is clear that the protocol is correct. Bob can determine the string `X|_{I_C}`
(except with negligible probability `2^{−n}` the set `I_C` is non-empty) and hence obtains `S_C`."

For every `x`, `θ`, choice `c` and hash function `f = F_c`, honest Bob's output
`f(pad(X′|_{I_c}))` equals Alice's `S_c = f(pad(x|_{I_c}))` with probability one over his
measurement outcomes `X′`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem protocol1_correct {n ℓ : ℕ} (f : Hash n ℓ) (x : Fin n → Bool) (θ : Fin n → Basis)
    (c : Basis) :
    ∑ x' : Fin n → Bool, bobOutcomeProb x θ c x' *
      (if f (restrictPad x' (indexSet θ c)) = f (restrictPad x (indexSet θ c)) then 1 else 0) =
      1 := by sorry

end NoisyStorageOT
