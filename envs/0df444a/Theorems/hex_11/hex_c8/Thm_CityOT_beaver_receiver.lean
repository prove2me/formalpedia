-- Prove2me | Theorems.hex_11.hex_c8.Thm_CityOT_beaver_receiver
-- name    : CityOT.beaver_receiver
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:05.32931+00:00
-- url     : https://prove2.me/theorems/11c8a197-0b08-58bf-8576-01ae4d2fe388
-- title:
--   Beaver OT precomputation: receiver privacy (perfect)
-- statement:
--   Let $M$ be a finite abelian group. With $c$ uniform and $(r_0,r_1)$ uniform in $M^2$, the sender's view $((r_0,r_1),\sigma\oplus c)$ has the same distribution for any two choices $\sigma,\sigma'$: every test accepts it with the same probability.
-- source:
--   Beaver, Precomputing Oblivious Transfer, CRYPTO 1995, https://doi.org/10.1007/3-540-44750-4_8

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **Beaver precomputation: receiver privacy (perfect).** Over a uniform random OT
(`c` uniform, `(r₀, r₁)` uniform), the sender's view `((r₀, r₁), σ ⊕ c)` has the same
distribution for any two choices `σ, σ'`. -/
theorem beaver_receiver {M : Type} [AddCommGroup M] [Fintype M] (σ σ' : Bool)
    (A : (M × M) × Bool → Bool) :
    prob (fun w : Bool × (M × M) => A (beaverSView σ w.1 w.2) = true) =
      prob (fun w : Bool × (M × M) => A (beaverSView σ' w.1 w.2) = true) := by sorry

end CityOT
