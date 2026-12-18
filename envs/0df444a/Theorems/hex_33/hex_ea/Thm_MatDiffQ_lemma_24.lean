-- Prove2me | Theorems.hex_33.hex_ea.Thm_MatDiffQ_lemma_24
-- name    : MatDiffQ.lemma_24
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:03.876693+00:00
-- url     : https://prove2.me/theorems/33ea88bf-ef7a-5b4a-ac37-a4413bb7c3f8
-- title:
--   Lemma 24 — ⟨0|X_θ(t)|0⟩ = L_θ and the gap L_δ − L_θ > 2ϵ_δ decide the case
-- statement:
--   Let $A_\theta=-\sin\theta|0\rangle\langle0|-\sum_{n\ne0}|n\rangle\langle n|$, $X_\theta(t)=\int_0^tds\,e^{(t-s)A_\theta}$ (Eq. (2) with $C=1$, $B=D=0$), $0<\delta\le\pi/16$, $t>0$, $L_\theta=\int_0^tds\,\|e^{sA_\theta}\|$, $\epsilon_\delta=3L_\delta^2\sin\delta/100$. For $\theta=\delta$ (case i) or $\theta\in(2\delta,\pi-2\delta]$ (case ii): (a) $\langle0|X_\theta(t)|0\rangle=L_\theta=(1-e^{-t\sin\theta})/\sin\theta$; (b) in case ii, $L_\delta-L_\theta>2\epsilon_\delta$; (c) every $z$ with $|z-\langle0|X_\theta(t)|0\rangle|\le\epsilon_\delta$ has $\mathrm{Re}\,z\ge L_\delta-\epsilon_\delta$ in case i and $\mathrm{Re}\,z<L_\delta-\epsilon_\delta$ in case ii.
--
--   Differences from the source:
--   - reading: 'computing ⟨0|X(t)|0⟩ within error ϵ_δ allows one to determine whether θ belongs to case i) or ii)' → (a) the value, (b) the strict gap, (c) the threshold test Re z ≥ L_δ − ϵ_δ; reason: the proof (E4)-(E32) establishes exactly these
--   - encoding: the basis state |0⟩ of C^N → a distinguished index i₀ of any finite index set; reason: relabeling; same instances
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 24, p. 52

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 24** (arXiv:2605.16195v1, p. 52). Let `A_θ = −sin θ |0⟩⟨0| − ∑_{n≠0} |n⟩⟨n|`,
`X_θ(t) = ∫₀ᵗ ds e^{(t−s)A_θ}` (the solution (2) with `C = 1`, `B = D = 0`), `0 < δ ≤ π/16`,
`t > 0`, `L_θ = ∫₀ᵗ ds ‖e^{sA_θ}‖` and `ϵ_δ = 3 L_δ² sin δ / 100`; let either (i) `θ = δ` or
(ii) `θ ∈ (2δ, π − 2δ]`. Then
(a) `⟨0|X_θ(t)|0⟩ = L_θ = (1 − e^{−t sin θ})/sin θ`;
(b) in case (ii), `L_δ − L_θ > 2ϵ_δ`;
(c) hence an estimate `z` with `|z − ⟨0|X_θ(t)|0⟩| ≤ ϵ_δ` determines the case:
`Re z ≥ L_δ − ϵ_δ` in case (i) and `Re z < L_δ − ϵ_δ` in case (ii). -/
theorem lemma_24 {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (δ t : ℝ) (hδ : 0 < δ)
    (hδ' : δ ≤ Real.pi / 16) (ht : 0 < t) :
    let L : ℝ → ℝ := fun θ => ∫ s in (0 : ℝ)..t, specNorm (expT s (Atheta i₀ θ))
    let εδ : ℝ := 3 * L δ ^ 2 * Real.sin δ / 100
    let entry : ℝ → ℂ := fun θ => braket (Pi.single i₀ 1) (solX (Atheta i₀ θ) 0 1 0 t) (Pi.single i₀ 1)
    (∀ θ : ℝ, (θ = δ ∨ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ)) →
      entry θ = (L θ : ℂ) ∧ L θ = (1 - Real.exp (-(t * Real.sin θ))) / Real.sin θ) ∧
    (∀ θ : ℝ, 2 * δ < θ → θ ≤ Real.pi - 2 * δ → 2 * εδ < L δ - L θ) ∧
    (∀ (θ : ℝ) (z : ℂ), (θ = δ ∨ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ)) → ‖z - entry θ‖ ≤ εδ →
      (θ = δ → L δ - εδ ≤ z.re) ∧ (2 * δ < θ ∧ θ ≤ Real.pi - 2 * δ → z.re < L δ - εδ)) := by sorry

end MatDiffQ
