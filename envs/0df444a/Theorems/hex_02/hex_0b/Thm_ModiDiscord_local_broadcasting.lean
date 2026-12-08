-- Prove2me | Theorems.hex_02.hex_0b.Thm_ModiDiscord_local_broadcasting
-- name    : ModiDiscord.local_broadcasting
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:17.519731+00:00
-- url     : https://prove2.me/theorems/020b646a-f53f-5621-9fe1-6f5f22ae60f9
-- title:
--   Sec. V.A, Eq. (87) — an $N$-partite state can be locally broadcast iff it is fully classical; broadcastable conditional states commute
-- statement:
--   (i) For every $N\ge2$ and every $N$-partite finite-dimensional state $\rho$: $\rho$ can be locally broadcast (local channels $\Gamma_j:X_j\to X_j\otimes X_j'$ with $\mathrm{tr}_1\sigma=\mathrm{tr}_2\sigma=\rho$ for $\sigma=(\bigotimes_j\Gamma_j)(\rho)$) iff $\rho$ is fully classical, $\rho=\sum_zp_z\Pi_{z_1}\otimes\cdots\otimes\Pi_{z_N}$ (Eq. (87)).
--   (ii) If the conditional states $\{\rho_{B|a}\}$ of a classical-quantum state can be broadcast by one channel $\Gamma$ ($\mathrm{tr}_1\Gamma(\rho_{B|a})=\mathrm{tr}_2\Gamma(\rho_{B|a})=\rho_{B|a}$ for all $a$), they pairwise commute.
--
--   Differences from the source:
--   - encoding: local operations Γ = Γ_A ⊗ Γ_B ⊗ … acting on ρ ⊗ ω with blank states ω → local channels Γ_j : X_j → X_j ⊗ X_j' given by finite normalized Kraus families; reason: a channel on X_j ⊗ X_j' applied to · ⊗ ω_j is a channel X_j → X_j ⊗ X_j', and conversely
--   - reading: the set {ρ_{B|a}} of a CQ state Σ_a p_a Π_a ⊗ ρ_{B|a} → any finite family of states σ_a; reason: every finite family of states is the set of conditional states of a CQ state with p_a > 0
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. V.A, Eq. (87) (no local-broadcasting), p. 29

import Definitions.hex_8f.hex_9b.Def_ModiDiscord_Multipartite

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **No local broadcasting, Eq. (87)** (Piani et al., as presented in Modi et al.,
arXiv:1112.6238v3, Sec. V.A, p. 29). (i) For every number `N ≥ 2` of parties with finite-dimensional
systems, a state `ρ` can be locally broadcast (local channels `Γ_j` with
`tr_1 σ = tr_2 σ = ρ` for `σ = (⊗_j Γ_j)(ρ)`) iff it is fully classical,
`ρ = Σ_z p_z Π_{z_1} ⊗ ⋯ ⊗ Π_{z_N}` for rank-one orthonormal bases of all parties. (ii) Consequently
(standard no-broadcasting) if the conditional states `{ρ_{B|a}}` of a classical-quantum state can be
broadcast by one channel `Γ` (`tr_1 Γ(ρ_{B|a}) = tr_2 Γ(ρ_{B|a}) = ρ_{B|a}` for all `a`), they
pairwise commute. -/
theorem local_broadcasting :
    (∀ (N : ℕ), 2 ≤ N → ∀ (X : Fin N → Type) [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
        (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ), QAlgorithms.IsDensityMatrix ρ →
        (IsLocallyBroadcastable ρ ↔ IsFullyClassical ρ)) ∧
    (∀ {B : Type} [Fintype B] [DecidableEq B] (n : ℕ) (σ : Fin n → Matrix B B ℂ),
        (∀ a, QAlgorithms.IsDensityMatrix (σ a)) →
        (∃ (m : ℕ) (K : Fin m → Matrix (B × B) B ℂ), QAlgorithms.IsKrausFamily K ∧
          ∀ a, QAlgorithms.traceRight (QAlgorithms.krausApply K (σ a)) = σ a ∧
            QAlgorithms.traceLeft (QAlgorithms.krausApply K (σ a)) = σ a) →
        ∀ a a', Commute (σ a) (σ a')) := by sorry

end ModiDiscord
