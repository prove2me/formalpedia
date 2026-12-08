-- Prove2me | Theorems.hex_01.hex_73.Thm_WolfBosonicCap_conditional_entropy_bound
-- name    : WolfBosonicCap.conditional_entropy_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:35.44582+00:00
-- url     : https://prove2.me/theorems/0173426a-496c-5bf8-b03f-8c1ffa884089
-- title:
--   Gaussian conditional-entropy bound $Q(T)\ge S(\Gamma_A)-S(\Gamma)$
-- statement:
--   Let $T$ be an arbitrary channel from $N_{\mathrm{in}}$ modes to Alice's $N_A$ modes. Let $\psi$ be an arbitrary state of the input modes and of any number $N_B$ of reference modes held by Bob, such that $\rho_T=(T\otimes\mathrm{id})(\psi)$ has finite second moments, and let $\Gamma$ be its covariance matrix. Then
--   $$Q(T)\ge S(\Gamma_A)-S(\Gamma),$$
--   where $S(\gamma)$ is the entropy of the Gaussian state with covariance matrix $\gamma$ and $\Gamma_A$ is the block of the channel output (Alice).
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: d_k = tr[ρR_k], Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+], finite second moments → d_k = −i∂_kχ_ρ(0), Γ_kl = −2∂_k∂_lχ_ρ(0) − 2d_kd_l, finite second moments := χ_ρ is C²; reason: χ_ρ(tξ) is the characteristic function of the distribution of ξ·R in ρ; the identities are the standard moment formulas, with the same values
--   - encoding: S(Γ_A), S(Γ): entropy of the Gaussian state with CM Γ_A, Γ → gaussEntropy γ: entropy (bits) of the centered Gaussian state with covariance matrix γ; reason: the entropy of a Gaussian state depends only on its CM; the centered representative is used
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 2 ("Q(T) ≥ S(Γ_A) − S(Γ)")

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

/-- (arXiv:quant-ph/0606132v1, p. 2): for every channel `T` from `MIn` to Alice's modes `MA` and every state `ψ` of the input modes and
Bob's reference modes `MB` such that
`ρ_T = (T ⊗ id)(ψ)` has finite second moments, with covariance matrix `Γ`,
`Q(T) ≥ S(Γ_A) − S(Γ)`, `S(γ)` the entropy of the Gaussian state with covariance matrix `γ` and
`Γ_A` the block of the channel output (Alice). -/
theorem conditional_entropy_bound {MIn MA MB : Type} [Fintype MIn] [Fintype MA] [Fintype MB]
    (T : Op MIn → Op MA) (hT : IsTraceClassChannel T) (ψ : Op (MIn ⊕ MB)) (hψ : IsDensity ψ)
    (hmom : HasFiniteSecondMoments (applyFirst T ψ)) :
    gaussEntropy (blockA (covMat (applyFirst T ψ))) - gaussEntropy (covMat (applyFirst T ψ)) ≤
      qCap T := by sorry

end WolfBosonicCap
