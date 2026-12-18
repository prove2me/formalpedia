-- Prove2me | Theorems.hex_02.hex_6c.Thm_GaussEITomo_lemma_5
-- name    : GaussEITomo.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:21.213372+00:00
-- url     : https://prove2.me/theorems/026cd88d-84fb-5db9-91a6-3923f3b218d9
-- title:
--   Lemma 5 — beam splitter + homodyne on $\rho(V_1,m_1)\otimes\rho(V_2,m_2)$ gives $r\sim N(m_1+\bar m_2,(V_1+\bar V_2)/2)$
-- statement:
--   Let $\rho(V_1,m_1)$ and $\rho(V_2,m_2)$ be $n$-mode Gaussian states. Evolve $\rho(V_1,m_1)\otimes\rho(V_2,m_2)$ under the balanced beam splitter $U_B$, $B=H\otimes\mathbb 1_{2n}$, and measure by homodyne detection $\hat x_1,\dots,\hat x_n$ on the first output arm and $\hat p_{n+1},\dots,\hat p_{2n}$ on the second. Then $r=\sqrt2(x_1,p_2)\in\mathbb R^{2n}$ is distributed as
--
--   $$r\sim N\Big(m_1+\bar m_2,\ \frac{V_1+\bar V_2}{2}\Big),\qquad \bar m_2=(\mathbb 1_n\otimes Z)m_2,\quad \bar V_2=(\mathbb 1_n\otimes Z)V_2(\mathbb 1_n\otimes Z),\quad Z=\mathrm{diag}(1,-1).$$
--
--   In particular, if $\rho(V_2,m_2)$ is the vacuum ($m_2=0$, $V_2=\mathbb 1_{2n}$), $r\sim N(m_1,(V_1+\mathbb 1_{2n})/2)$.
--
--   Differences from the source:
--   - encoding: $U_S\rho U_S^\dagger$, $U_B(\rho_1\otimes\rho_2)U_B^\dagger$ and the homodyne outcome law → a state whose characteristic function is $\chi(S^{\mathsf T}\xi)$; the probability measure whose characteristic function is that of the state at the measured quadratures (`IsGaussianUnitaryImage`, `IsHomodyneXPLaw`); reason: states and probability measures are determined by their characteristic functions; $U_S^\dagger\hat RU_S=S\hat R$ (S23)
--   - encoding: $r=\sqrt2(x_1,p_2)$ with $x_1,p_2\in\mathbb R^n$ → the interleaved vector $r_{(j,0)}=\sqrt2(x_1)_j$, $r_{(j,1)}=\sqrt2(p_2)_j$; reason: the ordering in which $\mathbb 1_n\otimes Z$ acts as in (S28)-(S29)
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 5, p. 15, Eqs. (S28)-(S30)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock
import Definitions.hex_97.hex_52.Def_GaussEITomo_Sampling

open MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance oscillatorTensor)

namespace GaussEITomo

/-- **Lemma 5 (generalized heterodyne sampling via beam splitter and homodyne detection).**
arXiv:2508.14979v2, Lemma 5, p. 15, Eqs. (S28)-(S30).

Let `ρ₁ = ρ(V₁, m₁)` and `ρ₂ = ρ(V₂, m₂)` be `n`-mode Gaussian states (`GaussianAt`, vacuum
covariance `𝟙`, interleaved quadratures). Let `τ = U_B (ρ₁ ⊗ ρ₂) U_B†` for the balanced beam
splitter `B = H ⊗ 𝟙_{2n}` (arm 1 = `ρ₁`, arm 2 = `ρ₂`), and let `μ` be the joint law of the
homodyne outcomes `(x₁, p₂)` of `x̂₁, …, x̂ₙ` on arm 1 and `p̂_{n+1}, …, p̂_{2n}` on arm 2.
Then `r = √2(x₁, p₂) ∼ N(m₁ + m̄₂, (V₁ + V̄₂)/2)` with `m̄₂ = (𝟙ₙ ⊗ Z) m₂`,
`V̄₂ = (𝟙ₙ ⊗ Z) V₂ (𝟙ₙ ⊗ Z)`, `Z = diag(1, −1)` (S28)-(S29); in particular, if `ρ₂` is the vacuum
(`m₂ = 0`, `V₂ = 𝟙`), `r ∼ N(m₁, (V₁ + 𝟙)/2)` (S30).

**Formalization Note.** The outcome `(x₁, p₂)` is interleaved, `y (j, 0) = (x₁)_j`,
`y (j, 1) = (p₂)_j`; the law of `r` is the push-forward of `μ` by `y ↦ √2 y`. -/
theorem lemma_5 (n : ℕ) (ρ₁ ρ₂ : State (Occupation (Fin n)))
    (m₁ m₂ : InterleavedQuadrature (Fin n) → ℝ) (V₁ V₂ : OscillatorCovariance (Fin n))
    (h₁ : GaussianAt ρ₁.coefficients m₁ V₁) (h₂ : GaussianAt ρ₂.coefficients m₂ V₂)
    (τ : State (Occupation (Fin n ⊕ Fin n)))
    (hτ : IsGaussianUnitaryImage (beamSplitter n)
      (oscillatorTensor ρ₁.coefficients ρ₂.coefficients) τ.coefficients)
    (μ : Measure (InterleavedQuadrature (Fin n) → ℝ)) (hμ : IsHomodyneXPLaw τ.coefficients μ) :
    μ.map (fun y => Real.sqrt 2 • y) =
        gaussLaw (m₁ + (zflip (Fin n)).mulVec m₂)
          ((1 / 2 : ℝ) • (V₁ + zflip (Fin n) * V₂ * zflip (Fin n))) ∧
      (m₂ = 0 → V₂ = 1 →
        μ.map (fun y => Real.sqrt 2 • y) = gaussLaw m₁ ((1 / 2 : ℝ) • (V₁ + 1))) := by sorry

end GaussEITomo
