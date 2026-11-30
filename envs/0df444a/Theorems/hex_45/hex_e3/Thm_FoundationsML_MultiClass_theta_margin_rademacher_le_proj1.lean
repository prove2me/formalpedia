-- Prove2me | Theorems.hex_45.hex_e3.Thm_FoundationsML_MultiClass_theta_margin_rademacher_le_proj1
-- name    : FoundationsML.MultiClass.theta_margin_rademacher_le_proj1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:50:49.004363+00:00
-- url     : https://prove2.me/theorems/45e32412-22ce-588d-a592-7807bde297de
-- title:
--   $\widehat{\mathfrak R}_S(\widetilde H)\le 2k\,\widehat{\mathfrak R}_S(\Pi_1(H))$ for $\theta=2\rho$
-- statement:
--   This is the key Rademacher estimate in the proof of the multi-class margin bound (Theorem 9.2): the class of $\theta$-margins with $\theta=2\rho$ has empirical Rademacher complexity at most $2k$ times that of $\Pi_1(H)$.
--
--   Let $\mathcal Y=\{1,\dots,k\}$ with $k\ge1$, let $H$ be a bounded family of scoring functions $h:\mathcal X\times\mathcal Y\to\mathbb R$, let $f:\mathcal X\to\mathcal Y$ be the target labeling, $\rho>0$, and $S=(x_1,\dots,x_m)$ a sample. For $h\in H$ consider the $2\rho$-margin at the true label,
--   $$
--   \rho_{2\rho,h}(x,f(x))=h(x,f(x))-\max_{y\in\mathcal Y}\bigl(h(x,y)-2\rho\,1_{y=f(x)}\bigr).
--   $$
--   Then
--   $$
--   \widehat{\mathfrak R}_S\bigl(\{x\mapsto\rho_{2\rho,h}(x,f(x)):h\in H\}\bigr)\le 2k\,\widehat{\mathfrak R}_S(\Pi_1(H)).
--   $$
--
--   This is the inequality $\mathfrak R_m(\widetilde H)\le 2k\,\mathfrak R_m(\Pi_1(H))$ to which the book reduces Theorem 9.2 ("to complete the proof it suffices to show"), stated for each fixed sample. Combined with Talagrand's lemma for the $\frac1\rho$-Lipschitz loss $\Phi_\rho$ and the standard Rademacher bound, it yields the constant $\frac{4k}{\rho}$ in (9.10).
--
--   **Formalization Note.** $\widehat{\mathfrak R}_S$ is the platform's `EmpiricalRademacherComplexity` and $\Pi_1(H)$ is `Proj1 H`. The minimum $\min_{y'}(h(x,y)-h(x,y')+\theta 1_{y'=y})$ defining $\rho_{\theta,h}$ is written as $h(x,y)-\max_{y'}(h(x,y')-\theta1_{y'=y})$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, pp. 218-219 (PDF pp. 235-236), proof of Theorem 9.2: 'to complete the proof it suffices to show that R_m(H~) <= 2k R_m(Pi_1(H))' and the subsequent derivation.

import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2
import Definitions.hex_21.hex_dc.Def_FoundationsML_MultiClass_Proj1

namespace FoundationsML.MultiClass
theorem theta_margin_rademacher_le_proj1 {X : Type*} (k : ℕ) (hk : 1 ≤ k)
    (H : Set (X × Fin k → ℝ)) (hHb : ∃ M : ℝ, ∀ h ∈ H, ∀ z, |h z| ≤ M)
    (f : X → Fin k) (ρ : ℝ) (hρ : 0 < ρ) (m : ℕ) (S : Fin m → X) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ h ∈ H, g = fun x =>
          h (x, f x) - ⨆ y : Fin k, (h (x, y) - 2 * ρ * (if y = f x then 1 else 0))} S ≤
      2 * (k : ℝ) * EmpiricalRademacherComplexity (Proj1 H) S := by sorry

end FoundationsML.MultiClass
