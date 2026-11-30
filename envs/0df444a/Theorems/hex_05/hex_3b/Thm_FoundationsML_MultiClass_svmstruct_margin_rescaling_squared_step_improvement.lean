-- Prove2me | Theorems.hex_05.hex_3b.Thm_FoundationsML_MultiClass_svmstruct_margin_rescaling_squared_step_improvement
-- name    : FoundationsML.MultiClass.svmstruct_margin_rescaling_squared_step_improvement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:23:39.631134+00:00
-- url     : https://prove2.me/theorems/053b9ae4-518c-591a-8844-f74a3d7e4f57
-- title:
--   Cutting-plane step for $\mathrm{SVM}^{\triangle m}_2$ raises the dual by $\ge\varepsilon^2/(2(R_i^2+n/C))$ (Tsochantaridis et al., Prop. 15)
-- statement:
--   This is Proposition 15 of Tsochantaridis, Joachims, Hofmann and Altun (JMLR 2005). It gives a lower bound on the increase of the dual objective when the cutting-plane algorithm for the margin-rescaled, squared-slack structural SVM ($\mathrm{SVM}^{\triangle m}_2$) adds a violated constraint (step 10 of Algorithm 1).
--
--   Fix $n$ training instances and $C>0$. The dual variables $\alpha_r$ are indexed by a finite set $I$ of pairs $r=(i,y)$. Each index carries its instance $i(r)$, a difference vector $v_r=\delta\Psi_i(y)$ in a real inner-product space, and a loss value $\triangle_r=\triangle(y_i,y)$. In $\mathrm{SVM}^{\triangle m}_2$ the margin constraints read $\langle w,\delta\Psi_i(y)\rangle\ge\sqrt{\triangle(y_i,y)}-\xi_i$, and the dual objective is
--   $$
--   \Theta(\alpha)=\sum_r\sqrt{\triangle_r}\,\alpha_r-\frac12\sum_{r,q}\alpha_r\alpha_qJ_{rq},\qquad J_{rq}=\langle v_r,v_q\rangle+\mathbb 1\{i(r)=i(q)\}\frac nC .
--   $$
--   The associated primal quantities are
--   $$
--   w=\sum_r\alpha_rv_r,\qquad \xi_i=\sum_{r:\,i(r)=i}\frac{n\,\alpha_r}{C}.
--   $$
--   Suppose an index $\hat r$ violates its constraint by more than $\varepsilon>0$:
--   $$
--   \sqrt{\triangle_{\hat r}}-\langle w,v_{\hat r}\rangle>\xi_{i(\hat r)}+\varepsilon .
--   $$
--   Let $R\ge\|v_{\hat r}\|$; in the source $R_i=\max_y\|\delta\Psi_i(y)\|$. Then some step $\beta\ge0$ along the coordinate $\hat r$ increases the dual objective by at least
--   $$
--   \Theta(\alpha+\beta e_{\hat r})-\Theta(\alpha)\ \ge\ \frac{\varepsilon^2}{2\bigl(R^2+\frac nC\bigr)} .
--   $$
--   Re-optimizing over a working set that contains $\hat r$ can only increase the objective further.
--
--   This per-step bound gives the iteration bound $(C\bar\triangle\bar R^2+n\bar\triangle)/\varepsilon^2$ for $\mathrm{SVM}^{\triangle m}_2$ in Theorem 18 of the source.
--
--   **Formalization Note** No sign condition on $\alpha$ or on the losses is needed. The multi-index $(i,y)$ is abstracted to an index type with an instance map `own`; $n\ge1$ follows from the existence of the index $\hat r$.
-- source:
--   Tsochantaridis, Joachims, Hofmann and Altun, Large Margin Methods for Structured and Interdependent Output Variables, JMLR 6:1453-1484, 2005, https://www.jmlr.org/papers/volume6/tsochantaridis05a/tsochantaridis05a.pdf, Section 4.1, Proposition 15, p. 1467 (via Corollary 11, p. 1465; dual from Proposition 9)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem svmstruct_margin_rescaling_squared_step_improvement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (C : ℝ) (hC : 0 < C) (own : I → Fin n) (v : I → E) (Δ : I → ℝ)
    (α : I → ℝ) (r₀ : I) (ε R : ℝ) (hε : 0 < ε) (hR : ‖v r₀‖ ≤ R) :
    let K : I → I → ℝ := fun r q =>
      inner ℝ (v r) (v q) + if own r = own q then (n : ℝ) / C else 0
    let Θ : (I → ℝ) → ℝ := fun a => ∑ r, √(Δ r) * a r - 1 / 2 * ∑ r, ∑ q, a r * a q * K r q
    let w : E := ∑ r, α r • v r
    let ξ : Fin n → ℝ := fun i => ∑ r, if own r = i then (n : ℝ) * α r / C else 0
    ξ (own r₀) + ε < √(Δ r₀) - inner ℝ w (v r₀) →
    ∃ β : ℝ, 0 ≤ β ∧
      ε ^ 2 / (2 * (R ^ 2 + n / C)) ≤ Θ (fun q => α q + if q = r₀ then β else 0) - Θ α := by sorry

end FoundationsML.MultiClass
