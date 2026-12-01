-- Prove2me | Theorems.hex_2d.hex_5a.Thm_CryptologyCity_VSS_pedersen_binding
-- name    : CryptologyCity.VSS.pedersen_binding
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:19:00.931806+00:00
-- url     : https://prove2.me/theorems/2d5a43e1-13a2-42ce-9bac-5ec831c46355
-- title:
--   Pedersen VSS binding reduces to Pedersen commitment binding
-- statement:
--   Let $G=\langle g\rangle$ be finite of prime order $p$ and the points $\alpha_i$ distinct. For every cheating dealer $A$ (given $h\leftarrow G\setminus\{1\}$, it outputs commitments, one share per party, and two sets $S,S'$, and wins if $|S|=|S'|=t+1$, all shares in $S\cup S'$ pass Pedersen's check, and $\mathrm{rec}_S\ne\mathrm{rec}_{S'}$),
--   $$\Pr[A\text{ wins}]\;\le\;\mathrm{Adv}^{\mathrm{bind}}_{\mathrm{Ped}}(\texttt{dealerToBinding}(A)),$$
--   where the explicit adversary `dealerToBinding`$(A)$ outputs $C_0$ with the openings obtained by reconstructing $(\sigma,\rho)$ on $S$ and on $S'$.

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem pedersen_binding {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ}
    [Fact p.Prime] (g : G) (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (A : CheatingDealer G p t n) :
    vssBindingGame g α A true ≤ pedersenBindingAdv g p (dealerToBinding α A) := by sorry

end CryptologyCity.VSS
