-- Prove2me | Theorems.hex_02.hex_34.Thm_WolfBosonicCap_loss_amp_capacity
-- name    : WolfBosonicCap.loss_amp_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:52.881623+00:00
-- url     : https://prove2.me/theorems/02344500-a780-5c14-b2bc-ba1a6ce4f367
-- title:
--   Eq. (12) — capacity of attenuation and amplification channels, $Q(\eta)=\max\{0,\log_2|\eta|-\log_2|1-\eta|\}$
-- statement:
--   For $\eta\ge0$, let $T$ be the single-mode Gaussian channel with $X=\sqrt\eta\,\mathbb 1$ and $Y=|\eta-1|\,\mathbb 1$. For $0\le\eta\le1$ this is attenuation with transmissivity $\eta$ and vacuum environment; for $\eta>1$ it is amplification with gain $\sqrt\eta$. Its quantum capacity is
--   $$Q(\eta)=\max\{0,\log_2|\eta|-\log_2|1-\eta|\},$$
--   read in the extended reals: $Q(1)=+\infty$ (the identity channel). In particular $Q(\eta)=0$ exactly when $0\le\eta\le\frac12$ (Fig. 2: the capacity of the lossy channel vanishes from $l/l_a=\ln2$ on).
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - reading: max{0, log₂|η| − log₂|1 − η|} at η = 0 and η = 1 → capFormula η: +∞ at η = 1, 0 at η = 0 (log₂ 0 = −∞), the printed formula elsewhere; reason: the formula is undefined in ℝ at the endpoints; with log₂ 0 = −∞ it gives the identity channel's unconstrained capacity +∞ and 0 for the completely lossy channel (planning boundary reading)
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eq. (12), p. 3; channel definition p. 1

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

/-- Eq. (12) (arXiv:quant-ph/0606132v1, p. 3): the attenuation (`0 ≤ η ≤ 1`) or amplification
(`η > 1`) channel, the single-mode Gaussian channel with `X = √η 𝟙`, `Y = |η − 1| 𝟙`, has quantum
capacity `Q(η) = max{0, log₂|η| − log₂|1 − η|}` (`+∞` at `η = 1`, `0` at `η = 0`); in particular the
capacity vanishes exactly for `η ≤ 1/2` (Fig. 2: `l/l_a ≥ ln 2`). -/
theorem loss_amp_capacity (η : ℝ) (hη : 0 ≤ η) (T : Op (Fin 1) → Op (Fin 1))
    (hT : IsGaussianChannel (Real.sqrt η • (1 : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ))
      (|η - 1| • (1 : Matrix (Phase (Fin 1)) (Phase (Fin 1)) ℝ)) T) :
    qCap T = capFormula η ∧ (qCap T = 0 ↔ η ≤ 1 / 2) := by sorry

end WolfBosonicCap
