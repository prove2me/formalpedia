-- Prove2me | Theorems.hex_0c.hex_3e.Thm_CityLPN_alek_correct
-- name    : CityLPN.alek_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:56.384319+00:00
-- url     : https://prove2.me/theorems/0c3e4c76-0e1c-583b-bcb2-9277bbba2e0b
-- title:
--   Decryption error of Alekhnovich-style encryption
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. The encryption scheme has rows $I$ and columns $J$ (finite sets): the public key is $(A, b = As + e)$ with $A \in \mathbb{F}_2^{I\times J}$ uniform, the secret key is $s$, a bit $\mu$ is encrypted as $(c_1, c_2) = (r^{\mathsf T}A + e_1,\ \langle r, b\rangle + e_2 + \mu)$ and decrypted as $c_2 - \langle c_1, s\rangle$; all coordinates of $s, e, r, e_1$ and the bit $e_2$ are independent noise bits. For every message bit $\mu$, $$\Pr[\mathrm{Dec}(sk, \mathrm{Enc}(pk, \mu)) \ne \mu] = \tfrac12\Bigl(1 - (1 - 2\tau^2)^{|I| + |J|}(1 - 2\tau)\Bigr),$$ over the key-generation and encryption coins.
-- source:
--   M. Alekhnovich, More on average case vs approximation complexity, FOCS 2003, https://doi.org/10.1109/SFCS.2003.1238204; I. Damgård, S. Park, Is public-key encryption based on LPN practical?, 2012, https://eprint.iacr.org/2012/699 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Decryption error of Alekhnovich-style encryption.** With noise rate `τ`, `|I|` rows and
`|J|` columns, decryption of an honest ciphertext of `μ` fails with probability exactly
`(1 - (1 - 2τ²)^(|I| + |J|) (1 - 2τ)) / 2`: the error bit is `⟨r, e⟩ + ⟨e₁, s⟩ + e₂`. -/
theorem alek_correct (N : Noise) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (μ : ZMod 2) :
    prob (fun w : KC N I J × EC N I J =>
        alekDec (alekSK N w.1) (alekEnc N (alekPK N w.1) μ w.2) ≠ μ) =
      (1 - (1 - 2 * N.rate ^ 2) ^ (Fintype.card I + Fintype.card J) * (1 - 2 * N.rate)) / 2 := by
  sorry

end CityLPN
