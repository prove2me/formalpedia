-- Prove2me | Theorems.hex_33.hex_e1.Thm_CityTwinDH_cdh_twin_equiv
-- name    : CityTwinDH.cdh_twin_equiv
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:16.884023+00:00
-- url     : https://prove2.me/theorems/33e14062-e0b6-586c-b3b1-84b4be266580
-- title:
--   Twin Diffie–Hellman versus CDH: the easy directions
-- statement:
--   For every finite commutative group $G$ and $g\in G$: (a) for every twin DH adversary $A$, $\mathrm{Adv}^{\mathrm{2dh}}_{0}(A)\le\mathrm{Adv}^{\mathrm{dh}}(\mathsf{cdhOfTwin}(A))$, where $\mathsf{cdhOfTwin}(A)$ samples $x_2$, runs $A$ on $(X,g^{x_2},Y)$ answering every query `false`, and outputs the first component; (b) for every $q_d$ and CDH adversary $C$, $\mathrm{Adv}^{\mathrm{dh}}(C)^2\le\mathrm{Adv}^{\mathrm{2dh}}_{q_d}(\mathsf{twinOfCDH}(C))$, where $\mathsf{twinOfCDH}(C)$ outputs $(C(X_1,Y),C(X_2,Y))$ with independent coins.
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067, §1.2 and Theorem 1

import Mathlib
import Definitions.hex_45.hex_e5.Def_CityTwinDH

namespace CityTwinDH

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- **Twin DH versus CDH, the easy directions** (Cash–Kiltz–Shoup, §1.2 and Theorem 1).
(a) A twin DH adversary without decision queries (`qd = 0`) is no better than the CDH
adversary `cdhOfTwin A`.
(b) Conversely, running a CDH adversary `C` twice with independent coins solves the
(strong) twin DH problem with probability at least `AdvDH(C)²`, for every query bound. -/
theorem cdh_twin_equiv (g : G) :
    (∀ A : StAdv (twinFam g), advStrong g (twinFam g) 0 A ≤ advCDH g (cdhOfTwin g A)) ∧
    (∀ (qd : ℕ) (C : CDHAdv G),
      advCDH g C ^ 2 ≤ advStrong g (twinFam g) qd (twinOfCDH g C)) := by
  sorry

end CityTwinDH
