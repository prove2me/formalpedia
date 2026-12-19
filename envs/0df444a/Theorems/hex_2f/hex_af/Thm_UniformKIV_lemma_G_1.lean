-- Prove2me | Theorems.hex_2f.hex_af.Thm_UniformKIV_lemma_G_1
-- name    : UniformKIV.lemma_G_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:02.046649+00:00
-- url     : https://prove2.me/theorems/2fafa568-c7c6-59d9-a6cd-98485582eac9
-- title:
--   Effective dimension bound
-- statement:
--   For all $\rho_x,\rho_z,\omega_x,\omega_z$ and decay constants there are $C_x,C_z>0$ such that for every model satisfying the standing conditions with $c_{l}\omega_x s^{-1/(\rho_x-1)}\le\nu_s(S_x)\le c_{u}\omega_x s^{-1/(\rho_x-1)}$, similarly for $S_z$ ($\rho\in(1,2]$), and all $\lambda,\mu>0$: $n_z(\mu)\le C_z\mu^{-\rho_z}$, $m(\lambda,\mu)\le C_x\lambda^{-\rho_x}$ and $\tilde m(\lambda,\mu)\le C_x\lambda^{-\rho_x}$.
--
--   Differences from the source:
--   - reading: ν_s(S_x) ≍ ω_x s^{-1/(ρx-1)}, ν_s(S_z) ≍ ω_z s^{-1/(ρz-1)} (Assumptions G.1–G.2, ρ ∈ [1,2]) → PolyDecay with the two constants of ≍ explicit and ρ ∈ (1,2]; reason: ρ = 1 makes the exponent undefined; the constants of ≍ are part of the decay's constants
--   - reading: C_x = C_x(ρx, ωx), C_z = C_z(ρz, ωz) → C_x, C_z depend on (ρ, ω) and the two ≍ constants, and are chosen before the model; reason: the ≍ constants are part of the decay assumption
--   - encoding: local width σ(A, m) = (Σ_{s>m} ν_s(A))^{1/2}, tr(A) for a positive trace-class A → localWidth via Courant–Fischer eigenvalues and a real tsum; tr = posTrace = localWidthSq A 0; reason: agrees with Definition 3 for positive compact operators
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Lemma G.1, p. 90

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

universe u₁ u₂ u₃ u₄

/-- **Lemma G.1** (Effective dimension bound). Lob, Singh and Vijaykumar, *Uniform inference for
kernel instrumental variable regression*, arXiv:2511.21603v3, Lemma G.1, p. 90 (PDF 90).

Let `λ, µ > 0`. Under Assumptions G.1 and G.2 there are constants `C_z = C_z(ρz, ωz)`,
`C_x = C_x(ρx, ωx)` with `n_z(µ) ≤ C_z µ^{-ρz}`, `m(λ,µ) ≤ C_x λ^{-ρx}`, `m̃(λ,µ) ≤ C_x λ^{-ρx}`.

**Formalization Note.** Assumptions G.1–G.2 are `PolyDecay` with the two constants of `≍`
explicit (`cl ≤ cu`) and `ρ ∈ (1,2]`; the constants `C_x`, `C_z` are chosen before the model
(trap 8) and depend only on `(ρx, ωx, clx, cux)` resp. `(ρz, ωz, clz, cuz)` — the constants of
`≍` are part of "the constants" of the decay. The maintained conditions of Section 2.1 are
hypotheses (they make `S_x`, `S_z` trace class). -/
theorem lemma_G_1 :
    ∀ (ρx ρz ωx ωz clx cux clz cuz : ℝ), ∃ Cx > (0 : ℝ), ∃ Cz > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ), Standing M κx κz σbar →
      PolyDecay (Sx M) ρx ωx clx cux → PolyDecay (Sz M) ρz ωz clz cuz →
      ∀ (lam μ : ℝ), 0 < lam → 0 < μ →
        nz M μ ≤ Cz * μ ^ (-ρz) ∧ mEff M μ lam ≤ Cx * lam ^ (-ρx) ∧
          mtilde M μ lam ≤ Cx * lam ^ (-ρx) := by sorry

end UniformKIV
