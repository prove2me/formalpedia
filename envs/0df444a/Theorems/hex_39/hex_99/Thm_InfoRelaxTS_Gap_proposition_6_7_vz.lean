-- Prove2me | Theorems.hex_39.hex_99.Thm_InfoRelaxTS_Gap_proposition_6_7_vz
-- name    : InfoRelaxTS.Gap.proposition_6_7_vz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:28:19.693098+00:00
-- url     : https://prove2.me/theorems/3999b54a-8aa7-5f6e-a97a-b162efe73dd7
-- title:
--   Propositions 6–7 for IRS.V-Zero: suboptimality decomposition and probability matching
-- statement:
--   Propositions 6 (suboptimality decomposition) and 7 (generalized posterior sampling) of Min, Maglaras and Moallemi, for the IRS.V-Zero policy in the conjugate natural-exponential-family setting, stated in the recursive (outer-loop) form. The statement also includes weak duality for this policy.
--
--   Fix $K$ arms with $C^2$ log-partition functions satisfying $A_b''\le L$, a belief $y$ under which every arm's prior is proper, and a remaining horizon $n+1$. For an outcome $\omega\sim\mathcal I(y)$ write $\hat\mu_{b,i}(\omega)$ for the posterior predictive means and $S_{b,m}=\sum_{i<m}\hat\mu_{b,i}$. The inner V-Zero values are
--   $$
--   Q^*(\omega)=\max_{m\in\mathcal N_{n+1}}\sum_b S_{b,m_b},\qquad Q_a(\omega)=\max_{m\in\mathcal N_n}\sum_b S_{b,m_b+\mathbf 1\{b=a\}},
--   $$
--   where $Q_a$ is the clairvoyant value of pulling $a$ first. Let $\pi$ be IRS.V-Zero: it draws $\tilde\omega\sim\mathcal I(y)$, computes an optimal allocation $\tilde n^*(\tilde\omega)$ (measurable selector $\texttt{asel}$), and plays $A^*(\tilde\omega)=\arg\max_b\tilde n^*_b$ (measurable tie-break $\texttt{sel}$). Let $p_a=\pi(n+1,y)(\{a\})$, and write $y^{a,r}$ for the belief after observing reward $r$ from arm $a$. Then:
--
--   1. **(Probability matching, Prop. 7.)** $p_a=\mathbb P_{\omega\sim\mathcal I(y)}[A^*(\omega)=a]$ for every arm $a$.
--   2. **(Suboptimality decomposition, Prop. 6.)**
--   $$
--   W^{\rm VZ}(n+1,y)-V(\pi,n+1,y)=\sum_a p_a\,\mathbb E_{\mathcal I(y)}\big[Q^*-Q_a\big]+\sum_a p_a\,\mathbb E_{r\sim\mathrm{pred}_a(y)}\big[W^{\rm VZ}(n,y^{a,r})-V(\pi,n,y^{a,r})\big].
--   $$
--   3. **(Weak duality.)** $V(\pi,n+1,y)\le W^{\rm VZ}(n+1,y)$.
--
--   Unrolling item 2 along the sample path gives (185)–(186): the suboptimality gap is the expected sum of the instantaneous suboptimalities $Q^*_t-Q_t(A^\pi_t)$. Item 1 is the probability-matching property used in Lemma 7. Both are the starting point of the analysis of (62).
--
--   **Formalization Note** $V(\pi,\cdot,\cdot)$ is the outer-loop recursion of the shared setting file. The decomposition is stated one step at a time, which is the induction step of (185)–(187).
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.1-D.4.2: Proposition 6 (eqs. (185)-(187), p. 63) and Proposition 7 (eqs. (196)-(204), pp. 65-66), for the penalty z^{IRS.V-Zero}

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_6_7_vz {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ)) (sel : (Fin K → ℝ) → Fin K)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hsel_meas : Measurable sel) (hasel_meas : ∀ T', Measurable (asel T'))
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (n : ℕ) :
    (∀ a, vzPol M asel sel (n + 1) y {a} =
        I M y {ω | sel (fun b => ((asel (n + 1) (fun c i => muHat M y c i ω) b : ℕ) : ℝ)) = a}) ∧
    WVZ M (n + 1) y - V M (vzPol M asel sel) (n + 1) y =
      ∑ a, (vzPol M asel sel (n + 1) y {a}).toReal *
          ∫ ω, ((allocSet K (n + 1)).sup' (allocSet_nonempty (n + 1))
                  (fun m => allocPayoff (fun b i => muHat M y b i ω) m) -
                (allocSet K n).sup' (allocSet_nonempty n)
                  (fun m => allocPayoff (fun b i => muHat M y b i ω)
                    (Function.update m a (m a + 1)))) ∂(I M y) +
      ∑ a, (vzPol M asel sel (n + 1) y {a}).toReal *
          ∫ r, (WVZ M n (Function.update y a (U (y a) r)) -
            V M (vzPol M asel sel) n (Function.update y a (U (y a) r))) ∂(predLaw M a (y a)) ∧
    V M (vzPol M asel sel) (n + 1) y ≤ WVZ M (n + 1) y := by sorry

end InfoRelaxTS.Gap
