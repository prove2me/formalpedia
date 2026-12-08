-- Prove2me | Theorems.hex_43.hex_e2.Thm_SutterCapApprox_proposition_3_3
-- name    : SutterCapApprox.proposition_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:05.748753+00:00
-- url     : https://prove2.me/theorems/43e2b0be-2275-553d-a2a1-dd034ea89518
-- title:
--   Proposition 3.3 (corrected: continuous channel and cost, no isolated mass the budget can reach): (21) over measures equals (22) over densities
-- statement:
--   Let $R\subseteq\mathbb R_{\ge0}$ be compact, $M\ge1$, $x\mapsto\rho_x$ a continuous map from $R$ to the density matrices on $\mathbb C^M$, and $s$ a continuous cost on $R$ with budget $S$. Suppose that if $\min_Rs<S$, then $\mathrm{Leb}(R\cap B(x,\varepsilon))>0$ for every $x\in R$ and $\varepsilon>0$, and that if $S=\min_Rs$, then $\mathrm{Leb}(K\cap B(x,\varepsilon))>0$ for every $x\in K:=\{y\in R:s(y)\le S\}$ and $\varepsilon>0$ (both hold for an interval $R=[a,b]$, $a<b$, without constraint, i.e. $s=0$, $S=0$). Then the optimization problem (21) over Borel probability measures on $R$,
--   $$\sup\Big\{H\Big(\int_R\rho_x\,p(dx)\Big)-\langle p,H(\rho)\rangle:\ p\in P(R),\ \langle p,s\rangle\le S\Big\},$$
--   has the same value as (22), $C_{cq,S}(W)=\sup\{I(p,\rho):p\in D(R),\langle p,s\rangle\le S\}$ over probability densities on $R$.
--
--   Differences from the source:
--   - correction: R a compact subset of ℝ_{≥0}, s with Assumption 3.2 (lower semicontinuous), x ↦ ρ_x arbitrary, any S → x ↦ ρ_x continuous on R, s continuous on R; if min_R s < S, every point of R has neighbourhoods of positive Lebesgue measure in R; if S = min_R s, every point of K = {x ∈ R : s(x) ≤ S} has neighbourhoods of positive Lebesgue measure in K; reason: false as printed: (i) R = [0,1], s(0) = 0, s = 1 on (0,1] (lower semicontinuous, Assumption 3.2 holds), S = 0: δ₀ is feasible in (21) but no density has ∫ s p ≤ 0, so (22) is a supremum over ∅ (also with continuous s(x) = x: then K = {0}); (ii) no constraint, M = 2, ρ₀ = diag(3/4, 1/4), ρ_x = diag(1/4, 3/4) for x > 0: (21) ≥ 1 − H_b(1/4) > 0 via ½δ₀ + ½δ₁ while every density gives I = 0; (iii) R = [0,1] ∪ {2}, s = 0, S = 1, ρ₂ ≠ ρ_x = ρ₀ on [0,1] (continuous on R): ½δ₀ + ½δ₂ beats every density. Each regularity condition fails in one of these counterexamples, and with them densities spread over small positive-measure neighbourhoods approximate every feasible measure (with slack in the budget when S > min_R s); continuity is the regularity the cited proof [16, Prop. 3.4] uses. For S < min_R s both values are −∞. Excluded cases: discontinuous channels or costs; budgets S ≥ min_R s for which a point the budget can charge has a Lebesgue-null neighbourhood in R (resp. K)
--   - encoding: (21) (max over P(R)) and (22) (sup over D(R)) → EReal suprema over probability measures on ℝ carried by R, resp. densities on R; reason: −∞ on an empty feasible set; the maximum of (21) is the supremum
--   - encoding: Assumption 3.2 on s → not stated; reason: implied by continuity of s on compact R in finite dimension (K = (min_R s)·1)
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 3.3, p. 11

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
open Matrix MeasureTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 3.3 (corrected), arXiv:1407.8202v1, p. 11. Let `R ⊆ ℝ_{≥0}` be compact,
`x ↦ ρ_x` a continuous cq channel on `R` and `s` a continuous cost on `R` with budget `S`. Suppose
that, if `min_R s < S`, every point of `R` has neighbourhoods of positive Lebesgue measure in `R`,
and, if `S = min_R s`, every point of `K = {x ∈ R : s x ≤ S}` has neighbourhoods of positive
Lebesgue measure in `K`. Then the optimization problem (21) over Borel probability measures on `R`
has the same optimal value as (22) over probability densities on `R`:
`C_cq,S(W) = sup {I(p, ρ) : p ∈ D(R), ⟨p, s⟩ ≤ S}` (for `S < min_R s` both are `−∞`).
As printed (only Assumption 3.2 on `s`, any compact `R`, any channel) the claim is false; see the
item's differences. -/
theorem proposition_3_3 {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R)
    (hR0 : R ⊆ Set.Ici 0)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hρc : ContinuousOn ρ R)
    (s : ℝ → ℝ) (hsc : ContinuousOn s R) (S : ℝ)
    (hregR : sMinOn s R < S → ∀ x ∈ R, ∀ ε : ℝ, 0 < ε → 0 < volume (R ∩ Metric.ball x ε))
    (hregK : S = sMinOn s R → ∀ x ∈ {y | y ∈ R ∧ s y ≤ S}, ∀ ε : ℝ, 0 < ε →
      0 < volume ({y | y ∈ R ∧ s y ≤ S} ∩ Metric.ball x ε)) :
    capMeas ρ R s S = capDens ρ R s S := by sorry

end SutterCapApprox
