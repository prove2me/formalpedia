-- Prove2me | Theorems.hex_0d.hex_d9.Thm_SwitchbackFLD_eq_24_25
-- name    : SwitchbackFLD.eq_24_25
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:03.139687+00:00
-- url     : https://prove2.me/theorems/0dd9d1d2-589a-52b0-b48a-335f2890d31f
-- title:
--   Equations (24)–(25) — the total-sales plug-in estimator (21) equals q2(1 + q2/q1)(2C^(1) − C^(0) − C^(2))/ϵ
-- statement:
--   **Equations (24)–(25) (simplified unknown-arrival estimator, p. 21; derivation Appendix D.3, p. 43).** Consider the three-price design $S=(p^*,p^*-\epsilon,p^*-2\epsilon)$ with probabilities $q_0,q_1,q_2>0$, $q_0+q_1+q_2=1$. Let $C^{(i)}=\frac{1}{q_iT}\sum_{t=1}^TC_t\,1[p_t=p(i)]$ be the price-normalised total sales (15). Then the plug-in estimator (21)–(22), built from the reconstructions (20), satisfies, for every realisation (population, gap $\epsilon$, ending probability $\delta$, horizon $T$, price path),
--   $$\hat d(p^*)=q_2\Big(1+\frac{q_2}{q_1}\Big)\frac{(C^{(1)}-C^{(2)})-(C^{(0)}-C^{(1)})}{\epsilon}=q_2\Big(1+\frac{q_2}{q_1}\Big)\frac{2C^{(1)}-C^{(0)}-C^{(2)}}{\epsilon}.$$
--
--   Differences from the source:
--   - encoding: the identity for a realised experiment (T ≥ 1, ϵ > 0) → for every T and ϵ, with Lean's x / 0 = 0 at T = 0 or ϵ = 0; reason: at T = 0 or ϵ = 0 both sides are 0, so the extra instances are trivial conventions and every printed instance is included
-- source:
--   Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments with Forward-Looking Demand, arXiv:2410.14904v2, Section 6.2, Equations (24)–(25), p. 21 (derivation Appendix D.3, p. 43)

import Mathlib
import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators

namespace SwitchbackFLD

/-- **Equations (24)–(25)** (Wu, Johari, Syrgkanis and Weintraub, Switchback Price Experiments
with Forward-Looking Demand, arXiv:2410.14904v2, Section 6.2, p. 21; derivation in Appendix D.3,
p. 43). Using the aggregate total sales expressions, the estimate in Equation (21) can be
simplified as
`d̂(p*) = q2 (1 + q2/q1) ((C^(1) − C^(2)) − (C^(0) − C^(1)))/ϵ   (24)`
`      = q2 (1 + q2/q1) (2C^(1) − C^(0) − C^(2))/ϵ.             (25)`

**Formalization Note.** Three-price design `S = (p*, p* − ϵ, p* − 2ϵ)` with probabilities
`q_i > 0`, `Σ q_i = 1` (p. 18). `estTotal3` is the plug-in estimator (21)–(22) built from the
reconstructions (20); `Cagg … i` is `C^(i)` of (15), computed from the same total sales `C_t`.
The identity is pathwise: it holds for every population, gap, ending probability, horizon `T`
and price path (at `T = 0` and `ϵ = 0` both sides are `0` under Lean's `x / 0 = 0`). -/
theorem eq_24_25 (pstar : ℝ) (q : Fin 3 → ℝ) (hq : ∀ i, 0 < q i) (hqsum : ∑ i, q i = 1)
    (P : Population) (ϵ δ : ℝ) (T : ℕ) (ι : ℕ → Fin 3) :
    estTotal3 pstar q P ϵ δ T ι =
        q 2 * (1 + q 2 / q 1) *
          ((Cagg (threeS pstar ϵ) q δ P T ι 1 - Cagg (threeS pstar ϵ) q δ P T ι 2) -
            (Cagg (threeS pstar ϵ) q δ P T ι 0 - Cagg (threeS pstar ϵ) q δ P T ι 1)) / ϵ ∧
      estTotal3 pstar q P ϵ δ T ι =
        q 2 * (1 + q 2 / q 1) *
          (2 * Cagg (threeS pstar ϵ) q δ P T ι 1 - Cagg (threeS pstar ϵ) q δ P T ι 0 -
            Cagg (threeS pstar ϵ) q δ P T ι 2) / ϵ := by sorry

end SwitchbackFLD
