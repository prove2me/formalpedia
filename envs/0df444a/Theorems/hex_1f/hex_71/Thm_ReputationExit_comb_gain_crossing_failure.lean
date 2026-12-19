-- Prove2me | Theorems.hex_1f.hex_71.Thm_ReputationExit_comb_gain_crossing_failure
-- name    : ReputationExit.comb_gain_crossing_failure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:58:26.254863+00:00
-- url     : https://prove2.me/theorems/1f714546-cba9-507f-a1eb-408e16227844
-- title:
--   Failure of single crossing for comb-wiggle priors
-- statement:
--   Failure of single crossing for the gain at cost $c=1$ in the regime game of Luo, *Reputation in the Shadow of Exit*, for a prior that wiggles at infinitely many scales, observed through the tail comb noise.
--
--   **Noise.** For $M\in\mathbb R$ let
--   $$P_M(x)=\max\{1-16(x-\tfrac12)^2,0\}^2\,\max\{\cos(2\pi Mx),0\}^2 ,$$
--   a $C^1$ comb packet supported in $(\tfrac14,\tfrac34)$. For $a,K\ge0$ put $F(x)=\sum_{n\ge0}P_{Ke^{2n}}(x-2n)$ and
--   $$q(e)=Z_q^{-1}\operatorname{sech}(e)\big(1+a(F(e)+F(-e))\big).$$
--
--   **Prior.** Fix an amplitude $A>0$ and scales $s_k>0$ with $s_{k+1}(2k+5)\le s_k$, and put
--   $$W(\theta)=\sum_{k\ge0}A\,s_k\,P_{Ke^{2(k+1)}}\Big(\frac{1/2-\theta}{s_k}-2(k+1)\Big),\qquad \widetilde W(\theta)=W(\theta)+W(2\mu-\theta).$$
--   Let $h$ be a positive, bounded ($h\le H$), integrable, differentiable function, symmetric about $\mu$, with $|h'|\le S\,h$. The prior is $p=h(1+\widetilde W)/\int h(1+\widetilde W)$, and $G$ is the regime game with this prior $p$, noise density $q$, upper cost bound $\bar c$, cost function $\kappa$ and mean $\mu$.
--
--   **Hypotheses.**
--
--   1. $0<a\le\frac12$, $\mu\in(0,1)$ with $\mu\ge\frac58$, $0<A\le1$, $s_0\le\frac1{16}$ and $As_0\le1$.
--   2. With $C_k=A(16+4\pi Ke^{2(k+1)})$, the series $\sum_k C_ks_k$ converges and $2\sum_k C_ks_k\le\frac{1}{768(1+2a)^4}$.
--   3. On $[\frac38,\frac58]$ the function $h$ is $\eta$-Lipschitz and $h_{\rm lo}\le h\le h_{\rm hi}$, where $h_{\rm lo}>0$, $\eta\ge0$,
--   $$\eta\le\frac{h_{\rm lo}}{2000},\qquad 10^6(\eta+h_{\rm hi})\le K\,a\,A\,h_{\rm lo}.$$
--   4. For the index $m$, with $\sigma=s_{m+1}$, $E=e^{-(2m+5)}$ and $\delta=aAh_{\rm lo}/10^7$:
--   $$S\sigma\le\frac1{64(1+2a)^2},\qquad h_{\rm hi}\,A\,e^{-(2m+4)}\le\frac{h_{\rm lo}}{1000},$$
--   $$H e^{-1/(16\sigma)}\le\delta\sigma E,\qquad HAs_{m+2}\le\delta\sigma E,\qquad HAs_0\,e^{-(s_m(2m+2)-\sigma/16)/\sigma}\le\delta\sigma E.$$
--
--   **Conclusion.** At the noise level $\varsigma=s_{m+1}$ the game satisfies Assumption 3, and there are signals $y_1<y_2<y_3$ such that the gain from attacking at cost $c=1$ against the cutoff strategy with cutoff $y_i$, evaluated at the signal $y_i$, satisfies
--   $$\Delta_1(y_1)>0,\qquad \Delta_1(y_2)<0,\qquad \Delta_1(y_3)>0 .$$
--
--   The gain $y\mapsto\Delta_1(y)$ along the diagonal of cutoff strategies therefore changes sign at least twice, so the single-crossing property that the proof of Theorem 2 (p. 22, proof pp. 36–37) uses to identify the cutoff equilibrium at the commitment cost fails at the noise level $s_{m+1}$. Hypotheses 1–3 do not depend on $m$, and hypothesis 4 holds for every large $m$ once the scales $s_k$ decay fast enough. The wiggle of index $m+1$ is a copy of the noise packet of index $m+2$ at the scale $s_{m+1}$, and at this noise level the two resonate.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Theorem 2, p. 22, and its proof, pp. 36-37 (single crossing of the gain at the commitment cost); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Theorem 2 (p. 22) and its proof (pp. 36-37): for the tail comb noise and the comb-wiggle prior with wiggles accumulating at `1/2`, at the resonant noise level `sc (m+1)` Assumption 3 holds and the gain at cost `1` along the diagonal of cutoff strategies has the signs `+, -, +` at three signals. -/
theorem comb_gain_crossing_failure (a K : ℝ) (ha : 0 < a) (ha1 : a ≤ 1 / 2) (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa : ℝ → ℝ) (mu : ℝ) (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hmu8 : 5 / 8 ≤ mu)
    (h h' : ℝ → ℝ) (S Hb : ℝ)
    (hhd : ∀ t, HasDerivAt h (h' t) t) (hhpos : ∀ t, 0 < h t) (hhb : ∀ t, h t ≤ Hb)
    (hhint : Integrable h) (hhs : ∀ x, h (mu + x) = h (mu - x)) (hS : ∀ t, |h' t| ≤ S * h t)
    (hS0 : 0 ≤ S) (A : ℝ) (hA : 0 < A) (hA1 : A ≤ 1) (sc : ℕ → ℝ) (hsc : ∀ k, 0 < sc k)
    (hsep : ∀ k, sc (k + 1) * (2 * k + 5) ≤ sc k) (hs0 : sc 0 ≤ 1 / 16) (hA0 : A * sc 0 ≤ 1)
    (hsum : Summable (fun k : ℕ => A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k))
    (hG : 2 * ∑' k : ℕ, A * (16 + 4 * Real.pi * (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ)))) * sc k ≤
      1 / (768 * (1 + 2 * a) ^ 4))
    (η hlo hhi : ℝ) (hη : 0 ≤ η) (hhlo : 0 < hlo)
    (hlip : ∀ t t', t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) →
      t' ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8) → |h t - h t'| ≤ η * |t - t'|)
    (hlo_le : ∀ t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), hlo ≤ h t)
    (hhi_le : ∀ t ∈ Set.Icc (1 / 2 - 1 / 8 : ℝ) (1 / 2 + 1 / 8), h t ≤ hhi)
    (hK : 10 ^ 6 * (η + hhi) ≤ K * (a * A * hlo)) (hηlo : η ≤ hlo / 2000) (m : ℕ)
    (hSς : S * sc (m + 1) ≤ 1 / (64 * (1 + 2 * a) ^ 2))
    (hm : hhi * A * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 2)) ≤ hlo / 1000)
    (hT : Hb * Real.exp (-(1 / 8 / (2 * sc (m + 1)))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hN2 : Hb * A * sc (m + 2) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3)))
    (hP : Hb * (A * sc 0) * Real.exp (-((sc m * (2 * m + 2) - sc (m + 1) / 16) / sc (m + 1))) ≤
      a * A * hlo / 10 ^ 7 * sc (m + 1) * Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) + 3))) :
    let P : ℝ → ℝ → ℝ := fun M x =>
      max (1 - (4 * (x - 1 / 2)) ^ 2) 0 ^ 2 * max (Real.cos (2 * Real.pi * (M * x))) 0 ^ 2
    let F : ℝ → ℝ := fun x => ∑' n : ℕ, P (K * Real.exp (2 * n)) (x - 2 * n)
    let Zq : ℝ := ∫ e, (1 / Real.cosh e) * (1 + a * (F e + F (-e)))
    let q : ℝ → ℝ := fun e => (1 / Real.cosh e) * (1 + a * (F e + F (-e))) / Zq
    let W : ℝ → ℝ := fun θ => ∑' k : ℕ, A * sc k *
      P (K * Real.exp (2 * ((k + 1 : ℕ) : ℝ))) ((1 / 2 - θ) / sc k - 2 * ((k + 1 : ℕ) : ℝ))
    let Wt : ℝ → ℝ := fun θ => W θ + W (2 * mu - θ)
    let Z : ℝ := ∫ t, h t * (1 + Wt t)
    let p : ℝ → ℝ := fun θ => h θ * (1 + Wt θ) / Z
    let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, p, q⟩
    G.Assumption3 (sc (m + 1)) ∧
    ∃ y1 y2 y3 : ℝ, y1 < y2 ∧ y2 < y3 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y1).1 y1 ∧
      G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y2).1 y2 < 0 ∧
      0 < G.gain (sc (m + 1)) 1 (RegimeGame.cutoff y3).1 y3 := by sorry

end ReputationExit
