-- Prove2me | Theorems.hex_1d.hex_7a.Thm_CityRSA_hastad_attack
-- name    : CityRSA.hastad_attack
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:48.401141+00:00
-- url     : https://prove2.me/theorems/1d7a4918-86df-52a5-b389-60a8b393b788
-- title:
--   Hastad's broadcast attack on textbook RSA
-- statement:
--   Let $e\ge1$ and let $n_1,\dots,n_e$ be pairwise coprime moduli, each larger than the message $m\in\mathbb N$. Given the textbook RSA ciphertexts $c_i=m^e\bmod n_i$ and the moduli, the algorithm `hastad` combines the $c_i$ by the Chinese remainder theorem and takes the integer $e$-th root. It outputs exactly $m$: since $m^e<\prod_i n_i$, the CRT value equals $m^e$ over the integers.
-- source:
--   J. Hastad, Solving simultaneous modular equations of low degree, SIAM J. Comput. 17(2), 1988 (broadcast attack, simple form)

import Mathlib
import Definitions.hex_e0.hex_e9.Def_CityRSA

namespace CityRSA

/-- **Håstad's broadcast attack on textbook RSA.** If a message `m` is encrypted with the
same exponent `e ≥ 1` under `e` pairwise coprime moduli `nᵢ > m`, then `hastad` recovers `m`
from the `e` ciphertexts `m ^ e mod nᵢ` and the moduli. -/
theorem hastad_attack (e m : ℕ) (he : 0 < e) (ns : Fin e → ℕ)
    (hcop : Pairwise (fun i j => Nat.Coprime (ns i) (ns j))) (hm : ∀ i, m < ns i) :
    hastad e ((List.finRange e).map
      (fun i => ((rsaEnc (ns i) e (m : ZMod (ns i))).val, ns i))) = m := by sorry

end CityRSA
