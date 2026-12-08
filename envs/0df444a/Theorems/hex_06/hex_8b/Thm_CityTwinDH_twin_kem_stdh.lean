-- Prove2me | Theorems.hex_06.hex_8b.Thm_CityTwinDH_twin_kem_stdh
-- name    : CityTwinDH.twin_kem_stdh
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:14.224219+00:00
-- url     : https://prove2.me/theorems/068b062c-2d7d-5503-bef2-0ee1a83e5da9
-- title:
--   Twin ElGamal KEM is IND-CCA under strong twin DH in the random-oracle model
-- statement:
--   For the KEM with public key $(g^{x_1},g^{x_2})$ and key $H(Y,Y^{x_1},Y^{x_2})$: for every finite $K$, all $q_h,q_d$ and every adversary $A$ with at most $q_h$ hash and $q_d$ decapsulation queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{2KEM}}(A)\le\mathrm{Adv}^{\mathrm{2dh}}_{q_h}(\mathsf{kemRed}(A)).$$
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, proof of Theorem 4, equations (6)–(7)

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Twin ElGamal KEM is IND-CCA under strong twin DH in the ROM** (Cash–Kiltz–Shoup,
proof of Theorem 4, equations (6)–(7)). For the KEM with key `H(Y, Y^x₁, Y^x₂)`, every
adversary `A` with at most `qh` hash and `qd` decapsulation queries satisfies
`AdvCCA(A) ≤ Adv2DH(kemRed A)`, where `kemRed A` makes at most `qh` decision queries. -/
theorem twin_kem_stdh (g : G) (K : Type) [Fintype K] (qh qd : ℕ)
    (A : OAdv ((twinFam g).P × G × K) (KQ (twinFam g)) (Option K) Bool) :
    advKEM (twinFam g) K g qh qd A ≤
      advStrong g (twinFam g) qh (kemRed (twinFam g) K qh qd A) := by
  sorry

end CityTwinDH
