-- Prove2me | Theorems.hex_1f.hex_5e.Thm_AuctionDualityCert_theorem_12
-- name    : AuctionDualityCert.theorem_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:42.791482+00:00
-- url     : https://prove2.me/theorems/1f5e72ba-093d-5faa-aa2d-a6829fdd26f2
-- title:
--   Theorem 12 — upper bound on continuous revenue under the uniform distribution
-- statement:
--   **Theorem 12 [Upper Bound on Continuous Revenue under Uniform Distribution].** Let $D$ be the uniform distribution on $V=[0,v_{\max}]^{m\times n}$, $\mathcal G^C=\mathcal G_\Delta$ any coarse grid ($\Delta=v_{\max}/\rho$, $\rho\ge1$ an integer) with discretization $D^C$, and $\lambda^C\ge0$ any flow-conserving dual solution of the discrete problem on $\mathcal G^C$ (optimal or not). Then
--   $$\mathrm{Rev}(D)\le\mathbb E_{w\sim D^C}\,\mathbb E_{v\sim C(w)}\Big[\sum_j\max\big\{0,\max_i\big(\Phi^{\lambda^C}_{ij}(w)-(w_{ij}-v_{ij})\big)\big\}\Big],\qquad(33)$$
--   where $v\sim C(w)$ is uniform on the cell $C(w)$.
--
--   Differences from the source:
--   - encoding: $\mathbb E_{w\sim D^C}\mathbb E_{v\sim C(w)}$ → $\sum_w f^C(w)\cdot$ (Lebesgue average over the cell $C(w)$); reason: under uniform $D$ the conditional law on $C(w)$ is uniform
--   - reading: "$\lambda^C$ is a solution for a discretized problem" → any flow-conserving $\lambda^C\ge0$ (optimal or not); reason: p. 13: "the bound holds for any coarse grid and any flow-conserving $\lambda^C$, including $\lambda^C$ that are suboptimal"
--   - encoding: $\mathrm{Rev}(D)$, the supremum over DSIC/IR/feasible mechanisms → supremum over mechanisms with measurable $x,p$ and $f\sum_i p_i$ integrable on $V$; reason: $\mathrm{Rev}^{(x,p)}(D)$ is an integral; the real `sSup` is of a nonempty set bounded by $m v_{\max}$
--   - encoding: $R_\Delta(v)_{ij}=\Delta\lceil v_{ij}/\Delta\rceil$ (maps $0$ to the non-grid value $0$) → ceiling floored at $1$, so $0\mapsto\Delta$; reason: changes $R_\Delta$ only on a Lebesgue-null set
--   - encoding: $D^{\mathcal G}$, the discretization on $\mathrm{supp}(D^{\mathcal G})$ → a finite-support setting $E$ with `IsDiscretization M ρ E` (type sets = grid points of positive cell mass, PMF = cell masses); reason: the relation determines $E$; the LP (2) is posed on $\mathrm{supp}(D^{\mathcal G})$
--   - encoding: dual variables $\lambda_i^{v_{-i}}(v_i,v_i')$ indexed by $v_{-i}$ → indexed by a full type profile $v$ (carrying $v_{-i}$ and $v_i$), as in the published `FlowConservation`; reason: Lean convention; same objects
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Theorem 12, Eq. (33), p. 13

import Mathlib
import Definitions.hex_1b.hex_8b.Def_DSICCompComp_Supplement_FlowConservation
import Definitions.hex_74.hex_29.Def_AuctionDualityCert_Grid
import Definitions.hex_17.hex_70.Def_AuctionDualityCert_Discrete

open MeasureTheory

namespace AuctionDualityCert

open DSICCompComp.Supplement

/-- **Theorem 12 [Upper Bound on Continuous Revenue under Uniform Distribution]**
(arXiv:2606.10112v1, Theorem 12, Eq. (33), p. 13): let `D` be the uniform distribution on
`V = [0, v_max]^{m×n}`, `G^C = G_Δ` any coarse grid (`Δ = v_max/ρ`, `ρ ≥ 1` an integer) with
discretization `D^C`, and `λ^C ≥ 0` any flow-conserving dual solution of the discrete problem on `G^C`
(optimal or not). Then
`Rev(D) ≤ E_{w∼D^C} E_{v∼C(w)} [∑_j max{0, max_i (Φ^{λ^C}_ij(w) − (w_ij − v_ij))}]`,
where `v ∼ C(w)` is uniform on the cell `C(w)` of `w`.

**Formalization Note** `E_{w∼D^C}` is the sum over coarse type profiles weighted by `f^C(w)`;
`E_{v∼C(w)}` is the Lebesgue average over the cell `C(w)` (uniform `D` restricted to `C(w)`). -/
theorem theorem_12 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (hU : IsUniform M)
    (ρ : ℕ) (hρ : 1 ≤ ρ) (EC : FiniteSetting n m) (hEC : IsDiscretization M ρ EC)
    (lamC : DualVar EC) (hnn : ∀ i v w, 0 ≤ lamC i v w) (hFC : FlowConservation EC lamC) :
    contRev M ≤ ∑ w : (k : Fin n) → EC.S k, jointPMF EC w *
      ⨍ v in profileCell n m M.vmax ρ (fun k => (w k : Fin m → ℝ)),
        posMaxSum (fun i j => virtualValue EC lamC w i j - ((w i : Fin m → ℝ) j - v i j)) := by sorry

end AuctionDualityCert
