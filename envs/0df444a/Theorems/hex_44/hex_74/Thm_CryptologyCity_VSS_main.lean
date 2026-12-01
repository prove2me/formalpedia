-- Prove2me | Theorems.hex_44.hex_74.Thm_CryptologyCity_VSS_main
-- name    : CryptologyCity.VSS.main
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-01T00:18:58.892839+00:00
-- url     : https://prove2.me/theorems/44745296-43ab-43e2-9629-bd1ddbe7f524
-- title:
--   Pedersen VSS is perfectly hiding and binding under DLOG
-- statement:
--   Let $G=\langle g\rangle$ have prime order $p$, and let the $n$ evaluation points $\alpha_i\in\mathbb Z_p$ be distinct and nonzero. Then:
--
--   1. **Perfect hiding.** For every $h\ne1$, every coalition $T$ with $|T|\le t$ and all secrets $s_0,s_1$, the joint distribution of the Pedersen VSS commitments and the shares of the parties in $T$ is the same for $s_0$ and $s_1$.
--   2. **Binding.** For every cheating dealer $A$,
--   $$\Pr[A\text{ wins the VSS binding game}]\;\le\;\mathrm{Adv}^{\mathrm{dl}}(B_A),$$
--   where $B_A$ on input $X$ outputs $0$ if $X=1$, and otherwise runs `dealerToBinding`$(A)$ on $h=X$ and outputs $(m_0-m_1)(r_1-r_0)^{-1}$ from the two openings $(m_0,r_0),(m_1,r_1)$ it returns.

import Definitions.hex_e5.hex_71.Def_CityVSS

open scoped ENNReal

namespace CryptologyCity.VSS

theorem main {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p : ℕ} [Fact p.Prime]
    (g : G) (hg : IsCyclicGroupOfOrder g p) {n t : ℕ} (α : Fin n → ZMod p)
    (hα : Function.Injective α) (h0 : ∀ i, α i ≠ 0) :
    (∀ (h : G), h ≠ 1 → ∀ (T : Finset (Fin n)), T.card ≤ t → ∀ s₀ s₁ : ZMod p,
      (pedersenVSSView g h α T s₀ : PMF ((Fin (t + 1) → G) × (T → ZMod p × ZMod p))) =
        pedersenVSSView g h α T s₁) ∧
    (∀ A : CheatingDealer G p t n,
      vssBindingGame g α A true ≤
        dlogAdv g p (fun X => if X = 1 then PMF.pure 0 else
          (dealerToBinding α A X).map fun out =>
            (out.2.1.1 - out.2.2.1) * (out.2.2.2 - out.2.1.2)⁻¹)) := by sorry

end CryptologyCity.VSS
