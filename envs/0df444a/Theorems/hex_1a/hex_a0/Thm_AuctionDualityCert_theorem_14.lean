-- Prove2me | Theorems.hex_1a.hex_a0.Thm_AuctionDualityCert_theorem_14
-- name    : AuctionDualityCert.theorem_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:21.373346+00:00
-- url     : https://prove2.me/theorems/1aa0d913-1c5f-5d06-b640-42e96762d59f
-- title:
--   Theorem 14 — upper bound on continuous revenue under a general distribution, with vanishing correction
-- statement:
--   **Theorem 14 [Upper Bound on Continuous Revenue under General Distribution].** (a) For any value distribution $D$ of the model (independent bidders with densities $f_i$ on $[0,v_{\max}]^m$), any grid $\mathcal G$ of mesh $\Delta=v_{\max}/\rho$ with discretization $D^{\mathcal G}$, and any flow-conserving dual solution $\lambda^{\mathcal G}\ge0$, $\mathrm{Rev}(D)\le\mathrm{UB}_{\text{coarse}}+m\Delta\,\mathbb E_{t\sim\mathcal G}[\max_i\alpha_i(t)]$ (36), where $\mathrm{UB}_{\text{coarse}}=\sum_t f^{\mathcal G}(t)\sum_j\max\{0,\max_i\Phi^{\lambda^{\mathcal G}}_{ij}(t)\}$ is the coarse dual objective of $\lambda^{\mathcal G}$ and $\alpha_i(t)$ the normalized incoming-flow ratio of Lemma 13. (b) The correction term vanishes as $\Delta\to0$: if $\lambda^{\mathcal G}$ is produced by the absorbing-chain parameterization of Section 3.1 with leakage floor $\varepsilon\in(0,1)$, then $\mathbb E_{t\sim\mathcal G}[\max_i\alpha_i(t)]\le n(1-\varepsilon)/\varepsilon$, so $\mathrm{Rev}(D)\le\mathrm{UB}_{\text{coarse}}+mn\Delta(1-\varepsilon)/\varepsilon$.
--
--   Differences from the source:
--   - reading: "the correction term converges to zero as $\Delta\to0$" for any flow-conserving $\lambda^{\mathcal G}$ → (b): for $\lambda^{\mathcal G}$ from the Section 3.1 construction with leakage floor $\varepsilon$, $\mathbb E_t[\max_i\alpha_i(t)]\le n(1-\varepsilon)/\varepsilon$ and the correction is at most $mn\Delta(1-\varepsilon)/\varepsilon$; reason: for an arbitrary flow-conserving $\lambda^{\mathcal G}$ the clause has no content (adding a circulation $t\to t'\to t$ keeps (3) and makes $\alpha_i$ arbitrarily large); the proof (p. 15, "Boundedness of the correction term under the absorbing Markov chain parameterization") supplies this bound
--   - generalization: $(\Pi,\alpha)$ produced by the network $g_\theta$ and a softmax → arbitrary nonnegative $\Pi$ with row sums $1-\alpha(u)$, $\alpha(u)\ge\varepsilon$, depending on $v_{-i}$ only; reason: the proof of the bound uses only these properties
--   - encoding: the chain on the grid $\mathcal G_i$ → the chain on bidder $i$'s discrete types $\mathrm{supp}(D^{\mathcal G}_i)$; reason: the LP (2) has dual variables only on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: $\mathrm{Rev}(D)$, the supremum over DSIC/IR/feasible mechanisms → supremum over mechanisms with measurable $x,p$ and $f\sum_i p_i$ integrable on $V$; reason: $\mathrm{Rev}^{(x,p)}(D)$ is an integral; the real `sSup` is of a nonempty set bounded by $m v_{\max}$
--   - encoding: $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$ (maps $0$ to the non-grid value $0$) → ceiling floored at $1$, so $0\mapsto\Delta$; reason: changes $R_\Delta$ only on a Lebesgue-null set
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Theorem 14, Eq. (36), p. 14, and its proof, p. 15

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_68.hex_f5.Def_AuctionDualityCert_Chain

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Theorem 14 [Upper Bound on Continuous Revenue under General Distribution]**
(arXiv:2606.10112v1, Theorem 14, Eq. (36), p. 14, with the bound of its proof, p. 15).
(a) For any value model `D` (independent bidders with densities `f_i` on `[0, v_max]^m`), any grid `G`
of mesh `Δ = v_max/ρ` with discretization `D^G`, and any flow-conserving dual solution `λ^G ≥ 0`,
`Rev(D) ≤ UB_coarse + mΔ·E_{t∼G}[max_i α_i(t)]` (36), where `UB_coarse = ∑_t f^G(t) ∑_j max{0, max_i Φ^{λ^G}_ij(t)}`
is the coarse dual objective of `λ^G` and `α_i(t)` the normalized incoming-flow ratio.
(b) The correction term vanishes as `Δ → 0`, in the form the proof supplies: if `λ^G` is produced by the
absorbing-chain parameterization of Section 3.1 with leakage floor `ε ∈ (0, 1)`, then
`E_{t∼G}[max_i α_i(t)] ≤ n(1 − ε)/ε`, so `Rev(D) ≤ UB_coarse + mnΔ(1 − ε)/ε`.

**Formalization Note** In (b) the routing data `(Π, α)` are arbitrary nonnegative matrices with row sums
`1 − α(u)`, `α(u) ≥ ε`, depending on `v_{-i}` only (`hdep`); the chain is run on bidder `i`'s discrete
types `supp(D^G_i)`. `E_{t∼G}` is the sum weighted by `f^G(t)`. -/
theorem theorem_14 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (ρ : ℕ) (hρ : 1 ≤ ρ)
    (E : FiniteSetting n m) (hE : IsDiscretization M ρ E) :
    (∀ lamG : DualVar E, (∀ i v w, 0 ≤ lamG i v w) → FlowConservation E lamG →
      contRev M ≤ dualObjective E lamG +
        m * (M.vmax / ρ) * ∑ t : (k : Fin n) → E.S k, jointPMF E t * ⨆ i, inflowRatio E lamG t i) ∧
    ∀ (P : (i : Fin n) → ((k : Fin n) → E.S k) → Matrix (E.S i) (E.S i) ℝ)
      (al : (i : Fin n) → ((k : Fin n) → E.S k) → E.S i → ℝ) (ε : ℝ), 0 < ε → ε < 1 →
      (∀ i v u w, 0 ≤ P i v u w) → (∀ i v u, ∑ w, P i v u w = 1 - al i v u) →
      (∀ i v u, ε ≤ al i v u) →
      (∀ i v u, P i (Function.update v i u) = P i v ∧ al i (Function.update v i u) = al i v) →
        ∑ t : (k : Fin n) → E.S k, jointPMF E t * (⨆ i, inflowRatio E (chainDual E P al) t i) ≤
            n * (1 - ε) / ε ∧
          contRev M ≤ dualObjective E (chainDual E P al) + m * n * (M.vmax / ρ) * (1 - ε) / ε := by sorry

end AuctionDualityCert
