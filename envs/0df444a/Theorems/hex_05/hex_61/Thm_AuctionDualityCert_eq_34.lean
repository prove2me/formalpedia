-- Prove2me | Theorems.hex_05.hex_61.Thm_AuctionDualityCert_eq_34
-- name    : AuctionDualityCert.eq_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:11.33314+00:00
-- url     : https://prove2.me/theorems/056177da-5492-532a-8a1a-8f984c33ee31
-- title:
--   Eq. (34) — the lifted virtual value in terms of grid data and cell means
-- statement:
--   **Eq. (34).** For any value model, grid $\mathcal G_\Delta$ with discretization $D^{\mathcal G}$ and flow-conserving $\lambda^{\mathcal G}\ge0$, the virtual value (26) of the lifted kernel (Definition 9) satisfies, for almost every $v$ (with $f(v)>0$) and $t=R(v)$, $\Phi^\lambda_{ij}(v)=v_{ij}-\frac1{f^{\mathcal G}(t)}\sum_{t_i'\in\mathcal G_i}\lambda_i^{\mathcal G,t_{-i}}(t_i',t_i)\,(\zeta_{ij}(t_i')-v_{ij})$ for every bidder $i$ and item $j$.
--
--   Differences from the source:
--   - encoding: $\Phi^\lambda$ of Eq. (26), defined for a.e. $v$ with $f(v)>0$ → any jointly measurable version `Phi` (`IsVirtualValue`), asserted at a.e. $v$ with $f(v)>0$; reason: the density in (26) is defined only almost everywhere and $\Phi^\lambda$ only where $f>0$
--   - encoding: $t_i'\in\mathcal G_i$ → $t_i'\in\mathrm{supp}(D^{\mathcal G}_i)$; reason: the dual variables exist only on $\mathrm{supp}(D^{\mathcal G}_i)$; zero-mass points carry no flow
--   - encoding: $t=R(v)$ → every discrete type profile $t$ with $t_k=R(v_k)$ for all $k$; reason: at a.e. $v$ with $f(v)>0$ such $t$ exists
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$ (maps $0$ to the non-grid value $0$) → ceiling floored at $1$, so $0\mapsto\Delta$; reason: changes $R_\Delta$ only on a Lebesgue-null set
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Section 4.4, Eq. (34), p. 14

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_ec.hex_77.Def_AuctionDualityCert_LiftedKernel

open MeasureTheory

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Eq. (34), lifted virtual values** (arXiv:2606.10112v1, Section 4.4, Eq. (34), p. 14): for any value
model, grid `G_Δ` with discretization `D^G` and flow-conserving `λ^G ≥ 0`, the continuous virtual value
of the lifted kernel (Definition 9) satisfies, for almost every `v` with `t = R(v)`,
`Φ^λ_ij(v) = v_ij − (1/f^G(t)) ∑_{t_i' ∈ G_i} λ_i^{G,t_{-i}}(t_i', t_i) (ζ_ij(t_i') − v_ij)`.

**Formalization Note** `Phi` is any version of `Φ^λ` (`IsVirtualValue`); `Φ^λ` is defined only where
`f(v) > 0` (Eq. (26)), so the identity is asserted at almost every `v` with `f(v) > 0`; `t` is the
discrete type profile with `t_k = R(v_k)` for all `k`, and `t_i'` ranges over `supp(D^G_i)`. -/
theorem eq_34 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (E : FiniteSetting n m) (hE : IsDiscretization M ρ E)
    (lamG : DualVar E) (hnn : ∀ i v w, 0 ≤ lamG i v w) (hFC : FlowConservation E lamG)
    (Phi : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ)
    (hPhi : IsVirtualValue M (liftedKernel M ρ E lamG) Phi) :
    ∀ᵐ v ∂(volume.restrict (profileSpace n m M.vmax)), 0 < jointDensity M v →
      ∀ t : (k : Fin n) → E.S k, (∀ k, (t k : Fin m → ℝ) = roundVec (M.vmax / ρ) (v k)) →
        ∀ i j, Phi v i j = v i j - (jointPMF E t)⁻¹ *
          ∑ t' : E.S i, lamG i (Function.update t i t') (some (t i)) *
            (cellMean M ρ i (t' : Fin m → ℝ) j - v i j) := by sorry

end AuctionDualityCert
