-- Prove2me | Theorems.hex_3c.hex_ec.Thm_WolfBosonicCap_degradable_characterization
-- name    : WolfBosonicCap.degradable_characterization
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:53.133068+00:00
-- url     : https://prove2.me/theorems/3cec6de1-73ea-5eef-838e-6d518fbca727
-- title:
--   Eqs. (13)–(17) — characterization of degradable and anti-degradable Gaussian channels with $N_S=N_E$
-- statement:
--   Let $N_S=N_E$. Let $T$ be the Gaussian channel of a symplectic dilation $S=\begin{pmatrix}A&B\\C&D\end{pmatrix}$ whose blocks are all non-singular, with environment in the vacuum, so $T:\gamma\mapsto X\gamma X^T+Y$ with $X=D$ and $Y=CC^T$. Let $T_c\circ T^{-1}$ be the trace-preserving Gaussian map $\gamma\mapsto X'\gamma X'^T+Y'$ with
--   $$X'=BD^{-1},\qquad Y'=AA^T-BD^{-1}CC^TD^{-T}B^T .$$
--   Then:
--
--   1. $T$ is degradable $\iff$ $T_c\circ T^{-1}$ is completely positive (it is a channel);
--   2. $T_c\circ T^{-1}$ is completely positive $\iff$ (14): $(\mathbb 1+i\sigma)-K(\mathbb 1+i\sigma)K^T\ge0$ with $K=C^TD^{-T}\sigma D^{-1}C$;
--   3. (14) $\iff$ (15): $(2X\sigma X^T\sigma^T-\mathbb 1)Y\ge0$;
--   4. (14) $\iff$ (16) and (17): $(X\sigma X^T\sigma Y)-(X\sigma X^T\sigma Y)^T=0$ and $(X\sigma X^T\sigma Y)+(X\sigma X^T\sigma Y)^T+Y\le0$;
--   5. $T$ is anti-degradable $\iff$ the matrix of (14) is negative semidefinite $\iff$ the matrix of (15) is negative semidefinite.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
--   - encoding: p. 4 convention T: γ ↦ XγXᵀ + Y with X = D, Y = CγECᵀ, γE = 𝟙, S = (A B; C D) symplectic → T is IsGaussianChannel Dᵀ (C Cᵀ) T in the convention of Eq. (2) (χ_{T(ρ)}(ξ) = χ_ρ(Dᵀξ)e^{−ξ·CCᵀξ/4}), S = fromBlocks A B C D with SσSᵀ = σ_E ⊕ σ_S; reason: X_{p.4} = X_{Eq.(2)}ᵀ; the vacuum environment gives Y = CCᵀ; the channel of the dilation is the unique map with this action
--   - reading: '≥ 0', '≤ 0' for the real, generally non-symmetric matrices of (15), (17) → Matrix.PosSemidef / negative semidefinite, which include symmetry; reason: semidefiniteness presupposes Hermiticity; with this reading (15) ⟺ (16) ∧ (17), as the text asserts (planning reading)
--   - reading: 'A channel is degradable if T_c ∘ T⁻¹ is completely positive' → IsDegradable T ⟺ ∃ a channel with the Gaussian action (X'ᵀ, Y') of T_c ∘ T⁻¹; reason: the paper calls this a complete characterization; 'completely positive' for the trace-preserving Gaussian map means it is a channel
--   - encoding: N_S = N_E → environment and system modes share one finite type M; reason: equal numbers of modes; makes 'non-singular' meaningful for the square blocks B, C
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eqs. (13)–(17), p. 4; footnotes [15], [16], p. 5

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- Eqs. (13)–(17) (arXiv:quant-ph/0606132v1, p. 4, footnotes [15], [16]): a Gaussian channel with
`N_S = N_E`, given by a symplectic dilation `S = (A B; C D)` with non-singular blocks and vacuum
environment (`X = D`, `Y = CCᵀ`). `T` is degradable iff `T_c ∘ T⁻¹` (matrices `X' = BD⁻¹`,
`Y' = AAᵀ − BD⁻¹CCᵀD⁻ᵀBᵀ`) is completely positive, iff (14), iff (15), iff (16) ∧ (17); `T` is
anti-degradable iff the matrix of (14), equivalently of (15), is negative semidefinite. -/
theorem degradable_characterization {M : Type} [Fintype M]
    (A B C D : Matrix (Phase M) (Phase M) ℝ) (hS : IsSymplecticDilation A B C D)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hC : IsUnit C.det) (hD : IsUnit D.det)
    (T : Op M → Op M) (hT : IsGaussianChannel Dᵀ (C * Cᵀ) T) :
    (IsDegradable T ↔ ∃ G : Op M → Op M,
        IsGaussianChannel (B * D⁻¹)ᵀ (A * Aᵀ - B * D⁻¹ * (C * Cᵀ) * (D⁻¹)ᵀ * Bᵀ) G) ∧
    ((∃ G : Op M → Op M,
        IsGaussianChannel (B * D⁻¹)ᵀ (A * Aᵀ - B * D⁻¹ * (C * Cᵀ) * (D⁻¹)ᵀ * Bᵀ) G) ↔
      (mat14 C D).PosSemidef) ∧
    ((mat14 C D).PosSemidef ↔ (mat15 C D).PosSemidef) ∧
    ((mat14 C D).PosSemidef ↔ (mat16 C D = 0 ∧ (-(mat17 C D)).PosSemidef)) ∧
    (IsAntiDegradable T ↔ (-(mat14 C D)).PosSemidef) ∧
    (IsAntiDegradable T ↔ (-(mat15 C D)).PosSemidef) := by sorry

end WolfBosonicCap
