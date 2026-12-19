-- Prove2me | Theorems.hex_28.hex_01.Thm_PlaceboDiscontinuity_theorem_2_score_array_clt_pos
-- name    : PlaceboDiscontinuity.theorem_2_score_array_clt_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:03:17.929705+00:00
-- url     : https://prove2.me/theorems/28015f16-6dad-5d13-973e-a9f565cf9005
-- title:
--   CLT for the score array ($q\ge 1$): $a^\top\mathbf X_n\to_d N(0,a^\top\Sigma_x a)$
-- statement:
--   Work under the conditions of Theorem 2 in the sharp design, with at least one placebo coordinate ($q=\dim(w)\ge 1$), bandwidths $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$, and $\xi=c_h/c_b$. Let $X_{i,+}$ and $X_{i,-}$ be the score vectors of p. 65. They are built from the true residuals $\varepsilon_{i,y}=Y_i-g_\pm(D_i-d^*)-W_i^\top\gamma_\pm$ and $\varepsilon_{i,w_j}=W_{i,j}-\mu_{w_j}(D_i-d^*)$. Put
--
--   $$
--   \mathbf X_{n,\pm}=\frac{1}{\sqrt{nh_n}}\sum_{i=1}^nX_{i,\pm}.
--   $$
--
--   Then, for all fixed vectors $a_+$ and $a_-$ of the dimensions of $X_{i,+}$ and $X_{i,-}$,
--
--   $$
--   a_+^\top\mathbf X_{n,+}+a_-^\top\mathbf X_{n,-}\ \xrightarrow{d}\ N\bigl(0,\ a_+^\top\Sigma_{x,+}a_++a_-^\top\Sigma_{x,-}a_-\bigr),
--   $$
--
--   where $\Sigma_{x,\pm}$ are the matrices of Lemma F.11.
--
--   This is the Cramér–Wold form of the joint limit $(\mathbf X_{n,+},\mathbf X_{n,-})\to_d N(0,\operatorname{diag}(\Sigma_{x,+},\Sigma_{x,-}))$ in step i of the proof of Theorem 2. The plus and minus blocks are uncorrelated because every observation lies on one side of the cutoff.
--
--   **Formalization Note.** Convergence in distribution is `ConvInDistNormal`: distribution functions converge at continuity points of the normal limit. The hypothesis $q\ge1$ matches the paper, which always has a placebo outcome. Assumption 7d bounds the conditional $(2+\zeta)$-moment of $\varepsilon_y$ only inside its quantifier over $j\in\{1,\dots,\dim(w)\}$, so for $q=0$ it gives no such bound, and the Lyapunov step of the proof is unavailable.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Appendix F, proof of Theorem 2, step i (Lyapunov condition and Cramér-Wold device, pp. 66-68); Assumption 7d (p. 26); Lemma F.11 (p. 70).

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity
theorem theorem_2_score_array_clt_pos {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hsharp : M.IsSharp ε) (hq : 0 < q)
    (ap : XIdxP q → ℝ) (am : XIdxM q → ℝ) :
    ConvInDistNormal P (fun n ω =>
        ap ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
          am ⬝ᵥ ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω)))
      (ap ⬝ᵥ (O.SigmaXP K (ch / cb) g γ *ᵥ ap) + am ⬝ᵥ (O.SigmaXM K (ch / cb) g γ *ᵥ am)) := by sorry
end PlaceboDiscontinuity
