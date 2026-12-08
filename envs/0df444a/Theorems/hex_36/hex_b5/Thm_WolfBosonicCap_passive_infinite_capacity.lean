-- Prove2me | Theorems.hex_36.hex_b5.Thm_WolfBosonicCap_passive_infinite_capacity
-- name    : WolfBosonicCap.passive_infinite_capacity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:31.21514+00:00
-- url     : https://prove2.me/theorems/36b5a272-298a-5b9c-8843-d9f91ce46d6a
-- title:
--   Passive dilations with $N_E<N_S$ give $Q(T)=\infty$
-- statement:
--   Let $T$ be the Gaussian channel of a symplectic dilation $S=\begin{pmatrix}A&B\\C&D\end{pmatrix}$, with environment in the vacuum ($X=D$, $Y=CC^T$). Suppose $S$ is passive (number preserving: symplectic and orthogonal) and the environment has fewer modes than the system, $N_E<N_S$. Then some mode is transmitted unaffected: there is $u\neq0$ in the system phase space such that every $\xi$ in the plane spanned by $u$ and $\sigma u$ satisfies $CC^T\xi=0$ (no added noise) and $DD^T\xi=\xi$ (so $W_\xi\mapsto W_{D^T\xi}$ is a noiseless passive transformation of that mode). Moreover
--   $$Q(T)=\infty .$$
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: p. 4 convention T: γ ↦ XγXᵀ + Y with X = D, Y = CγECᵀ, γE = 𝟙, S = (A B; C D) symplectic → T is IsGaussianChannel Dᵀ (C Cᵀ) T in the convention of Eq. (2) (χ_{T(ρ)}(ξ) = χ_ρ(Dᵀξ)e^{−ξ·CCᵀξ/4}), S = fromBlocks A B C D with SσSᵀ = σ_E ⊕ σ_S; reason: X_{p.4} = X_{Eq.(2)}ᵀ; the vacuum environment gives Y = CCᵀ; the channel of the dilation is the unique map with this action
--   - encoding: 'there are always unaffected modes' → ∃ u ≠ 0 such that every ξ in span{u, σu} has CCᵀξ = 0 and DDᵀξ = ξ; reason: these are the Weyl directions of one mode (span{u, σu} is a symplectic plane), on which the channel W_ξ ↦ W_{Dᵀξ}e^{−ξ·CCᵀξ/4} adds no noise and acts by a passive (orthogonal symplectic) map, i.e. the mode passes unaffected up to the passive relabelling the paper allows
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 4 ("if S corresponds to a passive ... operation, then for N_E < N_S ... Q(T) = ∞")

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

/-- (arXiv:quant-ph/0606132v1, p. 4): if the symplectic dilation `S` of a Gaussian channel is passive
(symplectic and orthogonal, number preserving) and the environment has fewer modes than the system,
`N_E < N_S`, then there is an unaffected mode, spanned by phase-space directions `u ≠ 0` and `σu`,
on which the channel adds no noise (`Yξ = CCᵀξ = 0`) and acts isometrically (`DDᵀξ = ξ`, so
`W_ξ ↦ W_{Dᵀξ}` is a noiseless passive transformation of that mode), and `Q(T) = ∞`. -/
theorem passive_infinite_capacity {E S : Type} [Fintype E] [Fintype S]
    (hcard : Fintype.card E < Fintype.card S)
    (A : Matrix (Phase E) (Phase E) ℝ) (B : Matrix (Phase E) (Phase S) ℝ)
    (C : Matrix (Phase S) (Phase E) ℝ) (D : Matrix (Phase S) (Phase S) ℝ)
    (hP : IsPassiveDilation A B C D) (T : Op S → Op S) (hT : IsGaussianChannel Dᵀ (C * Cᵀ) T) :
    (∃ u : Phase S → ℝ, u ≠ 0 ∧ ∀ a b : ℝ,
      (C * Cᵀ).mulVec (a • u + b • (symplecticForm S).mulVec u) = 0 ∧
      (D * Dᵀ).mulVec (a • u + b • (symplecticForm S).mulVec u) =
        a • u + b • (symplecticForm S).mulVec u) ∧
    qCap T = ⊤ := by sorry

end WolfBosonicCap
