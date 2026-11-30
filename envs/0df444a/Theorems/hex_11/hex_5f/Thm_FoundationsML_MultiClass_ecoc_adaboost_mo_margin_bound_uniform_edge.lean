-- Prove2me | Theorems.hex_11.hex_5f.Thm_FoundationsML_MultiClass_ecoc_adaboost_mo_margin_bound_uniform_edge
-- name    : FoundationsML.MultiClass.ecoc_adaboost_mo_margin_bound_uniform_edge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:10:39.747166+00:00
-- url     : https://prove2.me/theorems/115f2dc5-920c-4fb9-82ef-e46cd0437e0d
-- title:
--   AdaBoost.MO with edge $\gamma$: small-margin fraction $\le \frac{\ell}{\rho}\big(\sqrt{(1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}}\big)^T\to0$
-- statement:
--   This is the consequence of Theorem 6 of Allwein, Schapire and Singer (2000) stated right after its proof (p. 132): with a uniform edge over random guessing, AdaBoost.MO drives the fraction of training examples with small margin to zero exponentially fast.
--
--   **Setting.** This is the setting of Theorem 6.
--   1. $M\in\{-1,+1\}^{\mathcal Y\times\ell}$ is a coding matrix whose distinct rows are at Hamming distance at least $\rho>0$.
--   2. AdaBoost.MO runs for $T\ge1$ rounds on a sample of size $m\ge1$ with $\pm1$-valued base hypotheses.
--   3. The weighted binary errors satisfy $0<\varepsilon_t<\tfrac12$.
--   4. The margin $M_{f,\eta}(x,y)$ is defined from the combined classifier through loss-based decoding, as in Eqs. (16)–(17) of the paper.
--
--   Assume moreover that the base learner has a uniform edge $\gamma\in(0,\tfrac12)$: $\varepsilon_t\le\tfrac12-\gamma$ for all $t$.
--
--   **Statement.** For every $\theta$ with $0\le\theta\le2\gamma$:
--   1. the fraction of training examples with small margin satisfies
--   $$\Pr_S\big[M_{f,\eta}(x,y)\le\theta\big]\;\le\;\frac{\ell}{\rho}\Big(\sqrt{(1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}}\Big)^{T};$$
--   2. if $\theta<\gamma$, then $\sqrt{(1-2\gamma)^{1-\theta}(1+2\gamma)^{1+\theta}}<1$.
--
--   So, for every $\theta<\gamma$, the fraction of training examples with margin at most $\theta$ decays to zero exponentially fast in the number of rounds $T$. Combined with the margin-based generalization bound (Theorem 3), this explains why boosting with output codes keeps improving the test error.
--
--   **Formalization Note.** The range $\theta\le2\gamma$ ensures that the per-round factor $2\sqrt{\varepsilon^{1-\theta}(1-\varepsilon)^{1+\theta}}$ is nondecreasing for $\varepsilon\in(0,\tfrac12-\gamma]$. That is what licenses replacing each $\varepsilon_t$ by $\tfrac12-\gamma$, and it covers the paper's regime $\theta<\gamma$. The objects $\varepsilon_t$, $\alpha_t$ and $F$ are `MHEpsilon`, `AdaBoostAlpha` and `MHEnsemble` on the relabeled sample, as in `ecoc_adaboost_mo_margin_bound`.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 5, discussion after the proof of Theorem 6, p. 132 ('if we assume that eps_t <= 1/2 - gamma ... If theta < gamma, then the expression inside the parentheses is smaller than one')

import Mathlib
import Definitions.hex_9d.hex_3d.Def_FoundationsML_MultiClass_AdaBoostMH

open FoundationsML.Boosting

namespace FoundationsML.MultiClass

theorem ecoc_adaboost_mo_margin_bound_uniform_edge {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, M r s = 1 ∨ M r s = -1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (S : Fin m → X) (y : Fin m → Y)
    (T : ℕ) (hT : 0 < T) (h : ℕ → X × Fin ℓ → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S (fun i s => M (y i) s) h t ∧
      MHEpsilon S (fun i s => M (y i) s) h t < 1 / 2)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hedge : ∀ t < T, MHEpsilon S (fun i s => M (y i) s) h t ≤ 1 / 2 - γ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ 2 * γ) :
    ((Finset.univ.filter fun i : Fin m =>
        (1 / 2) * (-(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
            (MHEpsilon S (fun i s => M (y i) s) h t)) *
          Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M (y i) s *
            MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
                (MHEpsilon S (fun i s => M (y i) s) h t)) *
              Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M r s *
                MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))))) ≤ θ).card : ℝ) / m ≤
      ((ℓ : ℝ) / ρ) * Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) ^ T ∧
    (θ < γ → Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) < 1) := by sorry

end FoundationsML.MultiClass
