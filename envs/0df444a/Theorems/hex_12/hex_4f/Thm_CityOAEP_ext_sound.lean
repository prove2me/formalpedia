-- Prove2me | Theorems.hex_12.hex_4f.Thm_CityOAEP_ext_sound
-- name    : CityOAEP.ext_sound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:54.048486+00:00
-- url     : https://prove2.me/theorems/124fd72d-592c-5cf0-a552-5745938ffd8a
-- title:
--   Plaintext extractors for OAEP and OAEP+ are sound and complete
-- statement:
--   Let $F$ be a correct trapdoor-permutation family and $(pk,sk)$ a generated key pair. For all random oracles and all query logs:
--   1. if the OAEP extractor, searching pairs $(r,s)$ of logged $G$- and $H$-queries, returns $m$ on $y$, then the real OAEP decryption of $y$ is $m$;
--   2. if $r$ is in the $G$-log and $s=(m,0)+G(r)$ is in the $H$-log, the extractor returns $m$ on the OAEP encryption of $m$ with randomness $r$;
--   3. if the OAEP+ extractor, searching logged $H'$-queries $(r,m)$, returns $m$ on $y$, then the real OAEP+ decryption of $y$ is $m$;
--   4. if $(r,m)$ is in the $H'$-log, the OAEP+ extractor returns $m$ on the OAEP+ encryption of $m$ with randomness $r$.
-- source:
--   E. Fujisaki, T. Okamoto, D. Pointcheval, J. Stern, RSA-OAEP is secure under the RSA assumption, CRYPTO 2001 / J. Cryptology 17(2), 2004, https://eprint.iacr.org/2000/061 (plaintext extractor in the proof of Theorem 1); V. Shoup, OAEP reconsidered, CRYPTO 2001 / J. Cryptology 15(4), 2002, https://eprint.iacr.org/2000/060 (simulated decryption oracle in the proof of Theorem 3)

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

/-- **Plaintext extractors are sound and complete** (FOPS01; Shoup 2001). For a correct
trapdoor permutation and every choice of the random oracles and query logs:
the OAEP extractor `oaepExt` only returns `some m` when the real decryption of `y` is
`some m`, and it decrypts every honest encryption `oaepEnc pk m r` whose `r` is in the
`G`-log and whose `s`-part is in the `H`-log; likewise the OAEP+ extractor `plusExt` is
sound, and decrypts `plusEnc pk m r` whenever `(r, m)` is in the `H'`-log. -/
theorem ext_sound {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) :
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
        (m : M),
      oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (m : M) (r : R),
      r ∈ gl → (oaepPad G H m r).1 ∈ hl →
        oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
        (m : M),
      plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (m : M) (r : R),
      (r, m) ∈ hl' →
        plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  sorry

end CityOAEP
