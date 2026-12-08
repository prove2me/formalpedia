-- Prove2me | Theorems.hex_1f.hex_c4.Thm_CityTwinDH_twin_heg_cca
-- name    : CityTwinDH.twin_heg_cca
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:16.339923+00:00
-- url     : https://prove2.me/theorems/1fc411d1-9dfe-5d4c-978d-f7629b4ed495
-- title:
--   Twin ElGamal KEM is IND-CCA under CDH in the random-oracle model
-- statement:
--   Let $|G|=p$ be prime. For the twin ElGamal KEM with key $H(Y,Y^{x_1},Y^{x_2})$, every finite $K$, all $q_h,q_d$ and every adversary $A$ with at most $q_h$ hash and $q_d$ decapsulation queries,
--   $$\mathrm{Adv}^{\mathrm{cca}}_{\mathrm{2KEM}}(A)\le\mathrm{Adv}^{\mathrm{dh}}\big(\mathsf{twinRed}_{q_h}(\mathsf{kemRed}(A))\big)+\frac{q_h}{p}.$$
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, Theorem 4 (KEM form)

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Twin ElGamal KEM is IND-CCA under CDH in the ROM** (Cash–Kiltz–Shoup, Theorem 4, KEM
form). In a group of prime order `p`, for the KEM with public key `(g^x₁, g^x₂)` and key
`H(Y, Y^x₁, Y^x₂)`, every adversary `A` with at most `qh` hash and `qd` decapsulation
queries satisfies `AdvCCA(A) ≤ AdvDH(twinRed (kemRed A)) + qh / p`. -/
theorem twin_heg_cca (g : G) (hp : (Fintype.card G).Prime) (K : Type) [Fintype K]
    (qh qd : ℕ) (A : OAdv ((twinFam g).P × G × K) (KQ (twinFam g)) (Option K) Bool) :
    advKEM (twinFam g) K g qh qd A ≤
      advCDH g (twinRed g qh (kemRed (twinFam g) K qh qd A)) +
        (qh : ℝ) / (Fintype.card G : ℝ) := by
  sorry

end CityTwinDH
