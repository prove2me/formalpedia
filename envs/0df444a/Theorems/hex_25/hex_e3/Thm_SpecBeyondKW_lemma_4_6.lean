-- Prove2me | Theorems.hex_25.hex_e3.Thm_SpecBeyondKW_lemma_4_6
-- name    : SpecBeyondKW.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:51.726732+00:00
-- url     : https://prove2.me/theorems/25e344fc-a3ba-5ab9-89fc-c85cf62ae134
-- title:
--   Lemma 4.6 — bound on the symmetrized MGF of Z
-- statement:
--   In the setting of Lemma 4.3: if $|t|<n$ and $O$ is PSD with $\|O\|_\infty\le1$, then
--   $$\mathbb E[e^{t(Z-Z')}]\le\exp\!\Big(\frac{t^2/n^2}{1-|t|/n}\big(\mathrm{tr}(O^2)+2n\,\mathrm{tr}(O^2|u\rangle\langle u|)\big)\Big).$$
--
--   Differences from the source:
--   - encoding: Z (Lemma 4.2’s construction from Y = ((n+D)/n) tr(O|v⟩⟨v|)) → zLaw D n O u: the law of G·Y with G ∼ gammaMeasure (n+D) (n+D) (shape n+D, rate n+D) independent of Y; reason: Mathlib parametrizes Gamma by rate = 1/scale; this is the Z of the proof of Proposition 4.1
--   - encoding: Z′ an independent copy → the product law zLaw ⊗ zLaw, with integrability of e^{t(Z−Z′)} in the conclusion; reason: Lean convention; avoids a vacuous Bochner integral
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 4.6, p. 28 (PDF 28)

import Mathlib
import Definitions.hex_19.hex_69.Def_SpecBeyondKW_ZVariable

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 4.6** (a bound on the symmetrized MGF of `Z`), arXiv:2607.27117v1, p. 28. In the setting of Lemma 4.3
(`Z′` an independent copy of `Z`, law `zLaw ⊗ zLaw` of `(Z, Z′)`): if `|t| < n` and `O` is positive
semidefinite with `‖O‖_∞ ≤ 1`, then `e^{t(Z−Z′)}` is integrable and
`E[e^{t(Z−Z′)}] ≤ exp( (t²/n²)/(1 − |t|/n) · (tr(O²) + 2n · tr(O² |u⟩⟨u|)) )`. -/
theorem lemma_4_6 (D n : ℕ) (hD : 0 < D) (hn : 0 < n) (u : Fin D → ℂ) (hu : IsUnitVec u)
    (O : Matrix (Fin D) (Fin D) ℂ) (hO : O.PosSemidef) (hOn : opNorm O ≤ 1) (t : ℝ)
    (ht : |t| < n) :
    Integrable (fun p : ℝ × ℝ => Real.exp (t * (p.1 - p.2)))
        ((zLaw D n O u).prod (zLaw D n O u)) ∧
      ∫ p, Real.exp (t * (p.1 - p.2)) ∂((zLaw D n O u).prod (zLaw D n O u)) ≤
        Real.exp ((t ^ 2 / (n : ℝ) ^ 2) / (1 - |t| / n) *
          (rtr (O * O) + 2 * n * rtr (O * O * pure u))) := by sorry

end SpecBeyondKW
