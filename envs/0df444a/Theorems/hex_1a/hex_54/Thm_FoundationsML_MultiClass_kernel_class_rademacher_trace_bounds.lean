-- Prove2me | Theorems.hex_1a.hex_54.Thm_FoundationsML_MultiClass_kernel_class_rademacher_trace_bounds
-- name    : FoundationsML.MultiClass.kernel_class_rademacher_trace_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:16.335162+00:00
-- url     : https://prove2.me/theorems/1a54d964-bb1c-57fe-93ce-cf2bdd84e611
-- title:
--   Kernel classes: $\frac{\Lambda}{\sqrt3}\frac{\sqrt{\mathrm{Tr}[K]}}{m}\le\widehat{\mathfrak R}_S(H)\le\Lambda\frac{\sqrt{\mathrm{Tr}[K]}}{m}$
-- statement:
--   This theorem gives the two-sided, data-dependent estimate of the empirical Rademacher complexity of kernel-based hypothesis sets used in DeepBoost (Cortes, Mohri and Syed, *Deep Boosting*, ICML 2014, Section 4). Because the bound is computed from the sample, DeepBoost can use it as the complexity penalty $r_j$ of such a family.
--
--   **Setting.**
--
--   - $K$ is a positive definite symmetric kernel on $\mathcal X$ with feature map $\Phi:\mathcal X\to\mathbb H$ into a real inner-product space, so $K(x,y)=\langle\Phi(x),\Phi(y)\rangle$.
--   - $\Lambda\ge0$, and
--   $$
--   H=\big\{x\mapsto\langle w,\Phi(x)\rangle:\ \|w\|\le\Lambda\big\}.
--   $$
--   - $S=(x_1,\dots,x_m)$, $m\ge1$, is a sample, and $\mathrm{Tr}[K]=\sum_{i=1}^mK(x_i,x_i)$ is the trace of the kernel matrix on $S$.
--
--   **Statement.**
--   $$
--   \frac{\Lambda}{m}\sqrt{\frac{\mathrm{Tr}[K]}{3}}\ \le\ \widehat{\mathfrak R}_S(H)\ \le\ \frac{\Lambda\sqrt{\mathrm{Tr}[K]}}{m}.
--   $$
--
--   For $\Lambda=1$, the upper bound is exactly the paper's $\sqrt{\mathrm{Tr}[K]}/m$. The paper's lower bound has the constant $1/\sqrt2$, which is the optimal Khintchine–Kahane constant (Latała–Oleszkiewicz). The lower bound here has the weaker constant $1/\sqrt3$, which comes from a fourth-moment argument. The estimate still pins down $\widehat{\mathfrak R}_S(H)$ up to a factor $\sqrt3$.
--
--   **Formalization Note.** The kernel is a function `K` with `K x y = ⟪Φ x, Φ y⟫`. The empirical Rademacher complexity is `EmpiricalRademacherComplexity` from `Definitions.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2`, an average over all $2^m$ sign vectors.
-- source:
--   Cortes, Mohri, Syed, Deep Boosting, ICML 2014 (https://proceedings.mlr.press/v32/cortesb14.pdf), Section 4, first paragraph: for H_k based on a PDS kernel with sample matrix K_k, the empirical Rademacher complexity is upper bounded by sqrt(Tr[K_k])/m and lower bounded by (1/sqrt 2) sqrt(Tr[K_k])/m. Upper bound: Mohri-Rostamizadeh-Talwalkar, Foundations of ML, Theorem 6.12 (kernel-based hypotheses); lower bound proved here with the weaker Khintchine-Kahane constant 1/sqrt 3 (fourth-moment argument) instead of the optimal 1/sqrt 2 (Latala-Oleszkiewicz)

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

namespace FoundationsML.MultiClass

open FoundationsML.MultiClass

open Finset in
theorem kernel_class_rademacher_trace_bounds {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (K : X → X → ℝ) (hK : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    {m : ℕ} (hm : 0 < m) (S : Fin m → X) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let H : Set (X → ℝ) := {g | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)}
    Λ * Real.sqrt ((∑ i, K (S i) (S i)) / 3) / m ≤ EmpiricalRademacherComplexity H S ∧
      EmpiricalRademacherComplexity H S ≤ Λ * Real.sqrt (∑ i, K (S i) (S i)) / m := by sorry

end FoundationsML.MultiClass
