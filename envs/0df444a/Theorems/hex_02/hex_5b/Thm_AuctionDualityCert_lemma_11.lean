-- Prove2me | Theorems.hex_02.hex_5b.Thm_AuctionDualityCert_lemma_11
-- name    : AuctionDualityCert.lemma_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:45.487166+00:00
-- url     : https://prove2.me/theorems/025b0269-3bb2-54a5-a5b6-80cdc6fd2e8a
-- title:
--   Lemma 11 — continuous weak duality (corrected: joint measurability and finite total flow)
-- statement:
--   **Lemma 11 [Continuous Weak Duality].** Let $\lambda$ be a dual kernel that conserves flow in the sense of Eq. (23), is jointly measurable in $(v_{-i},v_i)$ and has finite total flow $\int_V\lambda_i^{v_{-i}}(v_i,V_i\cup\{\varnothing\})\,dv<\infty$ for every $i$. Then for every DSIC/IR feasible mechanism $(x,p)$, $\int_V f(v)\sum_i p_i(v)\,dv\le\int_V f(v)\sum_i\sum_j x_{ij}(v)\Phi^\lambda_{ij}(v)\,dv$ (27). Consequently $\mathrm{Rev}(D)\le\sup_{x\text{ feasible}}\int_V f(v)\sum_{i,j}x_{ij}(v)\Phi^\lambda_{ij}(v)\,dv=\int_V f(v)\sum_j\max_i(\Phi^\lambda_{ij}(v))_+\,dv$.
--
--   Differences from the source:
--   - correction: Lemma 11 for every kernel conserving flow in the sense of (23) → added premises: joint measurability of $(v_{-i},v_i)\mapsto\lambda_i^{v_{-i}}(v_i,A)$ and of the sink mass (`hjm`), and finite total flow $\int_V\lambda_i^{v_{-i}}(v_i,V_i\cup\{\varnothing\})dv<\infty$ (`hfin`); reason: the proof integrates over $v_{-i}$ (Definition 8 gives measurability in $v_i$ only) and regroups with Tonelli because "$\lambda$ is finite by assumption" (p. 12); excluded: kernels whose total flow is not integrable, where the right-hand side of (27) need not be an integral. The Definition 9 lift and the cell-translation kernel satisfy both
--   - correction: Eq. (23): $\lambda_i^{v_{-i}}(v_i,V\cup\{\varnothing\})$ → $\lambda_i^{v_{-i}}(v_i,V_i\cup\{\varnothing\})$; reason: notation: the kernel is a measure on $V_i\cup\{\varnothing\}$ (Definition 8) and the proofs of Lemmas 10, 11 use $V_i$; no instance is excluded
--   - encoding: the pointwise a.e. identity (23) with the inflow density $\int_{V_i}\lambda(u_i,dv_i)du_i$; a.e. $v_{-i}$ → equality of measures on $V_i$ (outflow density, $f$-density plus inflow measure); a.e. profile $v\in V$; reason: an a.e. identity of densities is the equality of the measures they define; the condition does not depend on $v_i$
--   - encoding: $\Phi^\lambda$ of Eq. (26), defined for a.e. $v$ with $f(v)>0$ → any jointly measurable version `Phi` (`IsVirtualValue`), asserted at a.e. $v$ with $f(v)>0$; reason: the density in (26) is defined only almost everywhere and $\Phi^\lambda$ only where $f>0$
--   - encoding: $\mathrm{Rev}(D)$, the supremum over DSIC/IR/feasible mechanisms → supremum over mechanisms with measurable $x,p$ and $f\sum_i p_i$ integrable on $V$; reason: $\mathrm{Rev}^{(x,p)}(D)$ is an integral; the real `sSup` is of a nonempty set bounded by $m v_{\max}$
--   - encoding: a feasible allocation $x$ in the supremum → measurable $x$ with $x\ge0$, $\sum_i x_{ij}\le1$ on $V$; reason: the objective is an integral of $x$
--   - encoding: $\lambda_i^{v_{-i}}(v_i,\cdot)$ a measure on $V_i\cup\{\varnothing\}$ → a measure on $V_i$ plus a sink mass; reason: same data
-- source:
--   Yanchen Jiang, David C. Parkes and Tonghan Wang, Duality for Optimal Multi-Item, Multi-Bidder Auction Design: Revenue Certificates through Deep Learning, arXiv:2606.10112v1, Lemma 11, Eq. (27), p. 12

import Mathlib
import Definitions.hex_bd.hex_e2.Def_AuctionDualityCert_Kernel

open MeasureTheory
open scoped ENNReal

namespace AuctionDualityCert

/-- **Lemma 11 [Continuous Weak Duality]** (arXiv:2606.10112v1, Lemma 11, p. 12): let `λ` be a dual
kernel (Definition 8) that conserves flow in the sense of Eq. (23), and `Φ^λ` its virtual value
(Eq. (26)). Then for every DSIC/IR feasible mechanism `(x, p)`,
`∫_V f(v) (∑_i p_i(v)) dv ≤ ∫_V f(v) (∑_i ∑_j x_ij(v) Φ^λ_ij(v)) dv` (27). Consequently
`Rev(D) ≤ sup_{x feasible} ∫_V f(v) (∑_{i,j} x_ij(v) Φ^λ_ij(v)) dv = ∫_V f(v) (∑_j max_i (Φ^λ_ij(v))_+) dv`.

**Formalization Note** Two premises are added (declared as a correction): `hjm`, joint measurability of
`(v_{-i}, v_i) ↦ λ_i^{v_{-i}}(v_i, A)` and of the sink mass (Definition 8 gives measurability in `v_i`
only, and the proof integrates over `v_{-i}`); `hfin`, finite total flow
`∫_V λ_i^{v_{-i}}(v_i, V_i ∪ {∅}) dv < ∞` (the proof's "λ is finite by assumption", used for its Tonelli
regrouping). `Phi` is any version of `Φ^λ` (`IsVirtualValue`). -/
theorem lemma_11 {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (M : ValueModel n m) (lam : DualKernel n m)
    (hK : IsDualKernel M lam) (hFC : FlowConserves M lam)
    (hjm : ∀ i, (∀ A, MeasurableSet A → Measurable fun v => lam.kernel i v A) ∧
      Measurable fun v => lam.sink i v)
    (hfin : ∀ i, ∫⁻ v in profileSpace n m M.vmax,
      (lam.kernel i v (valSet m M.vmax) + lam.sink i v) < ∞)
    (Phi : (Fin n → Fin m → ℝ) → Fin n → Fin m → ℝ) (hPhi : IsVirtualValue M lam Phi) :
    (∀ A : Mechanism n m, IsAdmissible M A →
      revenue M A ≤ ∫ v in profileSpace n m M.vmax,
        jointDensity M v * ∑ i, ∑ j, A.x v i j * Phi v i j) ∧
    contRev M ≤ sSup {r | ∃ x, IsFeasibleAlloc M x ∧
        r = ∫ v in profileSpace n m M.vmax, jointDensity M v * ∑ i, ∑ j, x v i j * Phi v i j} ∧
    sSup {r | ∃ x, IsFeasibleAlloc M x ∧
        r = ∫ v in profileSpace n m M.vmax, jointDensity M v * ∑ i, ∑ j, x v i j * Phi v i j} =
      ∫ v in profileSpace n m M.vmax, jointDensity M v * ∑ j, max 0 (⨆ i, Phi v i j) := by sorry

end AuctionDualityCert
