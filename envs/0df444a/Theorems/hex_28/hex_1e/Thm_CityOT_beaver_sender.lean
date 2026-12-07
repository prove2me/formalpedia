-- Prove2me | Theorems.hex_28.hex_1e.Thm_CityOT_beaver_sender
-- name    : CityOT.beaver_sender
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:05.332462+00:00
-- url     : https://prove2.me/theorems/281e2172-edbe-5354-aa3a-4976dea75028
-- title:
--   Beaver OT precomputation: sender privacy (perfect)
-- statement:
--   Let $M$ be a finite abelian group, and fix the receiver's choice $\sigma$. With $c$ uniform and $(r_0,r_1)$ uniform in $M^2$, the receiver's view is $(c,r_c,z_0,z_1)$ with $z_j=m_j+r_{j\oplus\sigma\oplus c}$.
--
--   If two message pairs agree on the chosen message, $m_\sigma=m'_\sigma$, then the receiver's view has the same distribution under $m$ and $m'$: every test accepts it with the same probability.
-- source:
--   Beaver, Precomputing Oblivious Transfer, CRYPTO 1995, https://doi.org/10.1007/3-540-44750-4_8

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **Beaver precomputation: sender privacy (perfect).** Over a uniform random OT, for a
choice `σ` and two message pairs `m, m'` with the same chosen message `m_σ = m'_σ`, the
receiver's view `(c, r_c, z₀, z₁)` has the same distribution. -/
theorem beaver_sender {M : Type} [AddCommGroup M] [Fintype M] (σ : Bool) (m m' : M × M)
    (hm : pick m σ = pick m' σ) (A : Bool × M × (M × M) → Bool) :
    prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m w.2) = true) =
      prob (fun w : Bool × (M × M) => A (beaverRView σ w.1 m' w.2) = true) := by sorry

end CityOT
