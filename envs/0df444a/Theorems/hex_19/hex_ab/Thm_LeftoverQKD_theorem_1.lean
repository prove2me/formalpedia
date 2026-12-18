-- Prove2me | Theorems.hex_19.hex_ab.Thm_LeftoverQKD_theorem_1
-- name    : LeftoverQKD.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:39:53.381613+00:00
-- url     : https://prove2.me/theorems/19ab2683-ca47-52e3-955f-6c6308824d65
-- title:
--   Theorem 1 — privacy amplification: $\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{(|\mathcal Z|-1)\kappa(\varepsilon)2^{-H^\varepsilon_{\min}(X|E)_\rho}}$
-- statement:
--   Let $\rho_{XE}$ be a finite-dimensional subnormalised classical–quantum state and $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho_{XE}}$. For every 2\*-universal family of hash functions $\mathcal H=\{h_s:\mathcal X\to\mathcal Z\}_{s\in\mathcal S}$ with uniform seed,
--
--   1. (2) $\displaystyle\Delta(\rho,\mathcal H)\le\varepsilon^2+\tfrac12\sqrt{(|\mathcal Z|-1)\,\kappa(\varepsilon)\,2^{-H^\varepsilon_{\min}(X|E)_\rho}}$ with $\kappa$ as in (3);
--   2. $1\le\kappa(\delta)\le4/3$ for every $0\le\delta<1$;
--   3. $\kappa(\delta)=1+2\delta^2+O(\delta^4)$ as $\delta\to0^+$.
--
--   Differences from the source:
--   - encoding: a finite-dimensional subnormalised CQ state $\rho_{XE}=\sum_x|x\rangle\langle x|\otimes\rho^x_E$ → its blocks `ρ : X → Matrix E E ℂ` (finite types), each positive semidefinite, with $\operatorname{Tr}\rho_{XE}\le1$; the operator is `cqOp ρ`; reason: the same objects; the smoothing in $H^\varepsilon_{\min}$ still ranges over all (not only CQ) subnormalised $\rho'_{XE}$, as in (A4)
--   - encoding: the real inequality with $\tfrac12\sqrt{\cdots 2^{-H^\varepsilon_{\min}(X|E)_\rho}}$ → the same inequality in $[0,\infty]$, with $2^{-H}$ computed by `twoPow` from the extended real $H^\varepsilon_{\min}$; reason: $H^\varepsilon_{\min}$ is extended-real valued in Lean; where it is finite (always, for $0\le\varepsilon<\sqrt{\operatorname{Tr}\rho}$) the two inequalities coincide
--   - encoding: seed uniform on $\mathcal S$; output alphabet $\mathcal Z$ → average over a nonempty finite type `S`; `[Nonempty Z]`; reason: a uniform seed needs $\mathcal S\ne\emptyset$; $\mathcal Z=\emptyset$ forces $X=\emptyset$, $\rho=0$, where $\varepsilon<\sqrt{\operatorname{Tr}\rho}$ fails, so no instance is excluded
--   - encoding: '$\kappa(\varepsilon)=1+2\varepsilon^2+O(\varepsilon^4)$ as $\varepsilon\to0$' → `(fun δ => kappa δ - 1 - 2 δ²) =O[𝓝[≥] 0] (fun δ => δ⁴)`; reason: $\kappa$ is defined for $\varepsilon\ge0$ (3), so the limit is one-sided
-- source:
--   Tan, Regula, Tomamichel, Making the most of leftovers: Improved privacy amplification for quantum key distribution, arXiv:2609.38306v1, Theorem 1, p. 4

import Mathlib
import Definitions.hex_58.hex_7a.Def_LeftoverQKD_Basic
import Definitions.hex_4b.hex_6c.Def_LeftoverQKD_Hashing
import Definitions.hex_68.hex_27.Def_LeftoverQKD_Divergence

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace LeftoverQKD

/-- **Theorem 1** (Privacy amplification; arXiv:2609.38306v1, p. 4). Let `ρ_XE` be a
finite-dimensional subnormalised classical–quantum state and `0 ≤ ε < √Tr ρ_XE`. For every
2\*-universal family of hash functions `{h_s : X → Z}_{s ∈ S}` (uniform seed on `S`):

(i) `Δ(ρ, H) ≤ ε² + ½ √((|Z| − 1) κ(ε) 2^{−H^ε_min(X|E)_ρ})` (2), with `κ` as in (3)
(computed in `ℝ≥0∞`, `2^{−H}` via `twoPow`);

(ii) `1 ≤ κ(δ) ≤ 4/3` for every `0 ≤ δ < 1`;

(iii) `κ(δ) = 1 + 2δ² + O(δ⁴)` as `δ → 0⁺`. -/
theorem theorem_1 {X Z S E : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] [Fintype S] [Nonempty S] [Fintype E] [DecidableEq E]
    (ρ : X → Matrix E E ℂ) (hρ : IsSubnormCQ ρ) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε < Real.sqrt (cqOp ρ).trace.re) (h : S → X → Z) (hH : IsTwoStarUniversal h) :
    ENNReal.ofReal (secrecy ρ h) ≤
      ENNReal.ofReal (ε ^ 2) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (((Fintype.card Z : ℝ) - 1) * kappa ε) *
          twoPow (-smoothHmin ε (cqOp ρ))) ^ ((1 : ℝ) / 2) ∧
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 → 1 ≤ kappa δ ∧ kappa δ ≤ 4 / 3) ∧
    (fun δ : ℝ => kappa δ - 1 - 2 * δ ^ 2) =O[𝓝[≥] 0] (fun δ : ℝ => δ ^ 4) := by sorry

end LeftoverQKD
