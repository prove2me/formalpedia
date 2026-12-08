-- Prove2me | Theorems.hex_37.hex_47.Thm_CityTwinDH_heg_cca_sdh
-- name    : CityTwinDH.heg_cca_sdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:16.913588+00:00
-- url     : https://prove2.me/theorems/374775d4-1917-55d2-a4d5-fbdb9040ab43
-- title:
--   Hashed ElGamal KEM is IND-CCA under strong DH in the random-oracle model
-- statement:
--   For the KEM with public key $X=g^x$ and key $H(Y,Y^x)$, $H:G\times G\to K$ a random oracle: for every finite $K$, all $q_h,q_d$ and every adversary $A$ with at most $q_h$ hash and $q_d$ decapsulation queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{KEM}}(A)\le\mathrm{Adv}^{\mathrm{sdh}}_{q_h}(\mathsf{kemRed}(A)),$$
--   where $\mathsf{kemRed}$ is the fixed oracle-patching reduction, which makes at most $q_h$ decision queries. The advantage is $|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|$.
-- source:
--   M. Abdalla, M. Bellare, P. Rogaway, The Oracle Diffie-Hellman Assumptions and an Analysis of DHIES, CT-RSA 2001 (full version: https://cseweb.ucsd.edu/~mihir/papers/dhies.pdf), Theorem 6 of the full version; R. Cramer, V. Shoup, Design and Analysis of Practical Public-Key Encryption Schemes Secure against Adaptive Chosen Ciphertext Attack, SIAM J. Comput. 33(1), 2003, https://eprint.iacr.org/2001/108, §10.4, Theorem 9; recalled in D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, §1.1

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Hashed ElGamal KEM is IND-CCA under strong DH in the ROM** (Cramer–Shoup 2003,
§10.4, Theorem 9; Abdalla–Bellare–Rogaway 2001; recalled in Cash–Kiltz–Shoup §1.1). For the KEM with
key `H(Y, Y^x)`, every adversary `A` with at most `qh` hash and `qd` decapsulation queries
satisfies `AdvCCA(A) ≤ AdvSDH(kemRed A)`, where the fixed oracle-patching reduction
`kemRed A` makes at most `qh` decision queries. -/
theorem heg_cca_sdh (g : G) (K : Type) [Fintype K] (qh qd : ℕ)
    (A : OAdv ((hegFam g).P × G × K) (KQ (hegFam g)) (Option K) Bool) :
    advKEM (hegFam g) K g qh qd A ≤
      advStrong g (hegFam g) qh (kemRed (hegFam g) K qh qd A) := by
  sorry

end CityTwinDH
