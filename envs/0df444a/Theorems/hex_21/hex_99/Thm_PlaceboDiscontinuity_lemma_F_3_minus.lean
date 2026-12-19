-- Prove2me | Theorems.hex_21.hex_99.Thm_PlaceboDiscontinuity_lemma_F_3_minus
-- name    : PlaceboDiscontinuity.lemma_F_3_minus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:26:02.898186+00:00
-- url     : https://prove2.me/theorems/2199abca-c02f-5ca3-8a52-b962e1b84109
-- title:
--   Lemma F.3 (left side): expansion of $\sqrt{nh_n}(\hat\nu_- - \nu_-)$
-- statement:
--   This is the left-side counterpart of Lemma F.3 (p. 62); the proof of Corollary 2 (p. 81) states that "the − IV terms are handled identically".
--
--   Work under the conditions of Theorem 2 with $h_n=c_hn^{-1/5}$, $b_n=c_bn^{-1/5}$, uniformly integrable conditional laws of $Y$, $W_j$, $Z_j$, $Z_jW_k$, $Z_jY$ given $D=d$ on $\mathcal D(\epsilon)$, and $\Psi_{-,1}$ invertible. Let $C=c_h^{5/2}$ and
--
--   $$
--   \nu_-=\big(g_-(0),\,h_ng_-'(0),\,\gamma_-^\top\big)^\top ,\qquad \varepsilon^-_{i,y}=Y_i-g_-(D_i-d^*)-W_i^\top\gamma_- ,
--   $$
--
--   where $g_-^{(m)}(0)$ are one-sided limits from the left. With the left-side local weights $\omega_{i,-}=h_n^{-1}\mathbf 1\{D_i<d^*\}K(|D_i-d^*|/h_n)$, we have
--
--   $$
--   \sqrt{nh_n}\,(\hat\nu_--\nu_-)=\hat\Psi_{-,1}^{-1}\Big(\sqrt{\tfrac{h_n}{n}}\sum_{i=1}^n\omega_{i,-}\begin{pmatrix}R_{i,1}\\ Z_i\end{pmatrix}\varepsilon^-_{i,y}\Big)+\Psi_{-,1}^{-1}\eta_{-,IV}+o_p(1),\qquad
--   \eta_{-,IV}=\tfrac C2\,g_-^{(2)}(0)\,\Omega_- .
--   $$
--
--   Together with Lemma F.3 it gives the expansion of both local IV estimators that enters the score representation of Corollary 2.
--
--   **Formalization Note.** Convergence in probability is coordinatewise, with outer probabilities. Assumption 7a states the smoothness of $\mu_y$ and $\mu_{w_j}$ to the left of the cutoff, not of $g_-$; in the proof, $g_-$ inherits this smoothness from the identity $\mu_y=g_-+\mu_w^\top\gamma_-$, which follows from the confounding bridge.
-- source:
--   Rahul Singh and Moses Stewart, Placebo Discontinuity Design, arXiv:2507.12693v2, https://arxiv.org/abs/2507.12693, Lemma F.3 (p. 62), left side as used in the proof of Corollary 2 (pp. 80-81: 'The − IV terms are handled identically').

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix

namespace PlaceboDiscontinuity

/-- Lemma F.3, left side (p. 62; "the − terms are handled identically", p. 81). Under the conditions
of Theorem 2 (and `Ψ_{−,1}` invertible), with `C = c_h^{5/2}` and `ν_− = (g_−(0), h_n g_−'(0), γ_−)`,
`√(nh_n)(ν̂_− − ν_−) = Ψ̂_{−,1}⁻¹ (√(h_n/n) Σ ω_{i,−}(R_{i,1}; Z_i)(Y_i − g_−(D_i − d*) − W_iᵀγ_−))
  + Ψ_{−,1}⁻¹η_{−,IV} + o_p(1)`, `η_{−,IV} = (C/2) g_−^{(2)}(0) Ω_−`. -/
theorem lemma_F_3_minus {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.minus).det) :
    ConvInProbVec P (fun n ω =>
        Real.sqrt (n * (bwSeq ch n)) • ((tuningAt K O.dstar ch cb n).nuHat Side.minus (path X ω) n -
            Sum.elim ![gDer Side.minus (g Side.minus) 0, bwSeq ch n * gDer Side.minus (g Side.minus) 1]
              (γ Side.minus)) -
          ((tuningAt K O.dstar ch cb n).PsiHat1 Side.minus (path X ω) n)⁻¹ *ᵥ
            (Real.sqrt ((bwSeq ch n) / n) • ∑ i ∈ Finset.range n,
            ((tuningAt K O.dstar ch cb n).wt Side.minus (bwSeq ch n) (X i ω) *
                O.residY (g Side.minus) (γ Side.minus) (X i ω)) •
              Sum.elim ((tuningAt K O.dstar ch cb n).R1 (X i ω)) (X i ω).Z) -
          (O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus))
      (fun _ => 0) := by sorry

end PlaceboDiscontinuity
