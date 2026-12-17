-- Prove2me | Theorems.hex_32.hex_a2.Thm_CliffStabSim_Update_proxy_hermitian
-- name    : CliffStabSim.Update.proxy_hermitian
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:52.117717+00:00
-- url     : https://prove2.me/theorems/32a24d92-bb10-578b-bddf-a7a79c67ca59
-- title:
--   Sec. VII B, Eqs. (156)-(158) — the Pauli-proxy version of a Hermitian dressed generator is Hermitian
-- statement:
--   Let $\hat P_{G_1},\dots,\hat P_{G_n}$ be a valid set of Pauli proxies, $M=G_j$ a Hermitian original generator, and $D_M$ an accumulated Pauli dressing. If the Pauli-dressed generator $\tilde M=D_MM$ is Hermitian, then its Pauli-proxy version
--   $$\hat P_{\tilde M}=D_M\hat P_M$$
--   is Hermitian.
--
--   This guarantees that each Pauli-proxy measurement of Algorithm 1 is a measurement of a Hermitian Pauli operator.
--
--   Differences from the source:
--   - reading: valid Pauli proxies (Eqs. (153), (154), independence) → IsValidProxySet, which includes Hermitian proxies; reason: Eq. (156) uses P̂_M^{-1} = P̂_M; with a non-Hermitian proxy such as P̂ = iX for G = Z and D_M = -I the conclusion fails, and the source's proxies are Hermitian stabilizer generators
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VII B, Eqs. (156)-(158), p. 24

import Mathlib
import Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy

open Matrix

namespace CliffStabSim.Update

/-- Sec. VII B, Eqs. (156)-(158) (arXiv:2609.16929v1, p. 24): for a valid set of Pauli proxies,
whenever a Pauli-dressed original generator `M̃ = D_M M` (with `M = G_j` Hermitian, `D_M` an
accumulated Pauli dressing) is Hermitian, its Pauli-proxy version `D_M P̂_M` is Hermitian. -/
theorem proxy_hermitian {n : ℕ} (F : FactoredGens n) (P : Fin n → Op n)
    (hP : IsValidProxySet F P) (j : Fin n) (hG : (F.gen j)ᴴ = F.gen j)
    (D : Op n) (hD : D ∈ accDressings F) (hM : (D * F.gen j)ᴴ = D * F.gen j) :
    (D * P j)ᴴ = D * P j := by sorry

end CliffStabSim.Update
