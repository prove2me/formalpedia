-- Prove2me | Theorems.hex_47.hex_88.Thm_BosonicChannelCLT_Main_corollary_3
-- name    : BosonicChannelCLT.Main.corollary_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:11.633493+00:00
-- url     : https://prove2.me/theorems/4788d1f5-5236-5d58-8fdd-1daca0fed348
-- title:
--   Corollary 3 — $C_Q(\mathcal N,E)\ge C_Q(\mathcal N_G,E)$ for linear channels with even scaling function
-- statement:
--   Let $\mathcal N$ be a single-mode linear bosonic channel, $\mathcal N^\dagger(D_z)=f(z)D_{L(z)}$, that satisfies the hypotheses of Theorem 1 and whose scaling function is even, $f(-z)=f(z)$. Let $\mathcal N_G$ be its Gaussification, the Gaussian channel with the matrices of Eq. (13). Then for every $E\ge0$,
--   $$C_Q(\mathcal N,E)\ \ge\ C_Q(\mathcal N_G,E).$$
--   In the formalization the left side is $\liminf_n\frac1n\tilde Q(\mathcal N^{\otimes n},nE)$ and the right side is $\limsup_n\frac1n\tilde Q(\mathcal N_G^{\otimes n},nE)$.
--
--   So the energy-constrained quantum capacity of a linear channel is bounded below by that of its Gaussification. The dephasing example shows that linearity cannot be dropped.
--
--   Differences from the source:
--   - generalization: C_Q(N,E) ≥ C_Q(N_G,E) with C_Q = lim_n (1/n)Q̃(·^{⊗n}, nE) → liminf for N ≥ limsup for N_G; reason: implies the printed inequality whenever the limits exist, as (15) presupposes (superadditivity and Fekete's lemma)
--   - encoding: I(R⟩B) = S(ω_B) − S(ω_RB) → EReal difference of entropies in [0, ∞]; reason: both entropies are finite for finite-energy inputs of these channels, so no instance changes
--   - reading: supremum over all pure states φ_RA → reference R a copy of A (unit vectors in ℓ²(ι × ι)); reason: every pure state on R ⊗ A has a Schmidt decomposition supported on a copy of A; the coherent information depends only on that
--   - encoding: N_G the Gaussification of N → every channel satisfying the Gaussian characteristic-function law with (gaussX N, gaussY N); reason: unique on trace-class inputs; Theorem 1 asserts existence
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Corollary 3, p. 5 (Eqs. (14)–(16))

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
import Definitions.hex_ff.hex_d3.Def_BosonicChannelCLT_Main_Capacity
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Corollary 3** (arXiv:2605.16782v1, Corollary 3, p. 5). Let `N` be a linear channel
(`N†(D_z) = f(z) D_{L(z)}`) satisfying the hypotheses of Theorem 1, with even scaling function
`f(−z) = f(z)`, and let `N_G` be its Gaussification. Then for every `E ≥ 0`,
`C_Q(N, E) ≥ C_Q(N_G, E)`; stated as `liminf_n (1/n) Q̃(N^{⊗n}, nE) ≥ limsup_n (1/n) Q̃(N_G^{⊗n}, nE)`. -/
theorem corollary_3 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (f : ℂ → ℂ) (L : ℂ →ₗ[ℝ] ℂ)
    (hlin : IsLinearChannel N f L) (hN : CLTHypotheses N) (heven : ∀ z, f (-z) = f z)
    (NG : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (hG : IsGaussianChannelWith (gaussX N) (gaussY N) NG)
    (E : ℝ) (hE : 0 ≤ E) :
    capUpper NG E ≤ capLower N E := by sorry

end BosonicChannelCLT.Main
