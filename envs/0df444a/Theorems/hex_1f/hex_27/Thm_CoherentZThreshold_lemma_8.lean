-- Prove2me | Theorems.hex_1f.hex_27.Thm_CoherentZThreshold_lemma_8
-- name    : CoherentZThreshold.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:29.963829+00:00
-- url     : https://prove2.me/theorems/1f27fa5a-0902-540f-9de9-afc13aea8e08
-- title:
--   Lemma 8: the Kotecký–Preiss condition for $z_\gamma$ and the polymer sum bound
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Let $\Delta\ge1$ bound the maximum degree of $\mathcal G_X$, $b>0$, $\delta$ as in (48), $z_\gamma=(\delta e^b)^{|\gamma|}$ and $x_b=\delta e^{b+1}$. Then
--   1. condition (128) $x_b<1/((e+1)\Delta+1)$ is equivalent to $\delta<e^{-(b+1)}/[(e+1)\Delta+1]$;
--   2. under (128), every polymer $\gamma$ satisfies $\sum_{\gamma'\not\sim\gamma}z_{\gamma'}e^{|\gamma'|}\le|\gamma|$ (129), the sum over polymers $\gamma'$ incompatible with $\gamma$ ($\gamma'=\gamma$ included);
--   3. under (128), $\sum_\gamma z_\gamma e^{|\gamma|}\le n\,x_b/(1-e\Delta x_b)$ (130).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: "$\Delta\ge1$ an upper bound on the maximum degree of $\mathcal G_X$" → a real $\Delta\ge1$ with $\deg(j)\le\Delta$ for every $j$; reason: the same condition; a natural-number bound is a special case
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Lemma 8, p. 15

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Lemma 8** (p. 15). Let `∆ ≥ 1` bound the maximum degree of `G_X`, `b > 0`, `δ` as in (48),
`z_γ = (δe^b)^{|γ|}` and `x_b = δe^{b+1}`. Condition (128) `x_b < 1/((e+1)∆+1)` is equivalent to
`δ < e^{−(b+1)}/[(e+1)∆+1]`; under it every polymer `γ` satisfies
`Σ_{γ' ≁ γ} z_γ' e^{|γ'|} ≤ |γ|` (129), and `Σ_γ z_γ e^{|γ|} ≤ n x_b/(1 − e∆x_b)` (130). -/
theorem lemma_8 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) (Δ : ℝ) (hΔ : 1 ≤ Δ) (hdeg : ∀ j, (degree C.HX j : ℝ) ≤ Δ) (b : ℝ) (hb : 0 < b) :
    (xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1) ↔
      deltaMax θ < Real.exp (-(b + 1)) / ((Real.exp 1 + 1) * Δ + 1)) ∧
    (xb θ b < 1 / ((Real.exp 1 + 1) * Δ + 1) →
      (∀ γ : Polymer C.HX,
        ∑ γ' ∈ Finset.univ.filter (fun γ' : Polymer C.HX => Incompatible C.HX γ' γ),
            zMaj θ b γ'.1 * Real.exp (γ'.1.card : ℝ) ≤ (γ.1.card : ℝ)) ∧
      ∑ γ : Polymer C.HX, zMaj θ b γ.1 * Real.exp (γ.1.card : ℝ) ≤
        (n : ℝ) * (xb θ b / (1 - Real.exp 1 * Δ * xb θ b))) := by sorry

end CoherentZThreshold
