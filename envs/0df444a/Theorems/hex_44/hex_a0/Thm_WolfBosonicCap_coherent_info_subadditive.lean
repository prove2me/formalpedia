-- Prove2me | Theorems.hex_44.hex_a0.Thm_WolfBosonicCap_coherent_info_subadditive
-- name    : WolfBosonicCap.coherent_info_subadditive
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:31.165337+00:00
-- url     : https://prove2.me/theorems/44a07a66-85b2-572e-8e13-48200558ae9b
-- title:
--   Eq. (10) — subadditivity of $J$ for degradable channels and Gaussian extremality
-- statement:
--   Let $T_0,\dots,T_{k-1}$ be degradable channels, $T_i$ from the modes $M_i$ to $M'_i$. Let $\rho$ be an input state of the modes $\bigsqcup_iM_i$ with finite second moments, and let $\rho_i$ be its reduced states. Then
--   $$J\Big(\rho,\bigotimes_iT_i\Big)\le\sum_iJ(\rho_i,T_i).$$
--   If moreover every $T_i$ is a Gaussian channel, then
--   $$\sum_iJ(\rho_i,T_i)\le\sum_iJ(\mathcal G(\rho_i),T_i),$$
--   where $\mathcal G(\rho_i)$ is the Gaussian state with the first and second moments of $\rho_i$.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: ⊗ᵢ Tᵢ for a set of channels → tensorCh T, a chosen channel P on the modes Σ i, M i with P(⊗ᵢρᵢ) = ⊗ᵢTᵢ(ρᵢ) for trace-class ρᵢ, for a family indexed by Fin k; reason: product operators span a trace-norm dense set and channels are trace-norm continuous, so P is unique on trace class; it exists for channels; every finite set is such a family
--   - encoding: T degradable: ∃ channel T′ with T′ ∘ T = T_c, T_c the conjugate channel of the (Gaussian) dilation → ∃ a complement T_c of T from some isometry (published Frontier18.P01.Complementary) and a channel T′ with T′ ∘ T = T_c on all states; reason: complements of a channel are related by partial isometries of their environments (Stinespring uniqueness), so degradability does not depend on the dilation
--   - encoding: d_k = tr[ρR_k], Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+], finite second moments → d_k = −i∂_kχ_ρ(0), Γ_kl = −2∂_k∂_lχ_ρ(0) − 2d_kd_l, finite second moments := χ_ρ is C²; reason: χ_ρ(tξ) is the characteristic function of the distribution of ξ·R in ρ; the identities are the standard moment formulas, with the same values
--   - reading: any input state ρ → input density operators with finite second moments; reason: the input domain of Eq. (7) under the mission's reading; G(ρᵢ) needs the covariance matrix of ρᵢ
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eq. (10), p. 3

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

/-- Eq. (10) (arXiv:quant-ph/0606132v1, p. 3): for degradable channels `Tᵢ` and every input state
`ρ` with finite second moments and reduced states `ρᵢ`, `J(ρ, ⊗ᵢ Tᵢ) ≤ ∑ᵢ J(ρᵢ, Tᵢ)`; if moreover
every `Tᵢ` is Gaussian, `∑ᵢ J(ρᵢ, Tᵢ) ≤ ∑ᵢ J(G(ρᵢ), Tᵢ)`. -/
theorem coherent_info_subadditive {k : ℕ} {M M' : Fin k → Type} [∀ i, Fintype (M i)]
    [∀ i, Fintype (M' i)] (T : ∀ i, Op (M i) → Op (M' i)) (hdeg : ∀ i, IsDegradable (T i))
    (ρ : Op (Σ i, M i)) (hρ : IsDensity ρ) (hmom : HasFiniteSecondMoments ρ) :
    cohInfo ρ (tensorCh T) ≤ ∑ i, cohInfo (marginal i ρ) (T i) ∧
    ((∀ i, IsGaussian (T i)) →
      ∑ i, cohInfo (marginal i ρ) (T i) ≤ ∑ i, cohInfo (gaussify (marginal i ρ)) (T i)) := by sorry

end WolfBosonicCap
