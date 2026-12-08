-- Prove2me | Theorems.hex_3d.hex_8b.Thm_PDPCPolar_pureLoss_capacity_achievable
-- name    : PDPCPolar.pureLoss_capacity_achievable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:00.506476+00:00
-- url     : https://prove2.me/theorems/3d8bc85a-f0b0-5a68-b50c-b685049d7065
-- title:
--   Pure-loss channel: every rate below $g(\eta\bar n)-g((1-\eta)\bar n)$ is achieved by the polar scheme with a truncated two-mode squeezed input
-- statement:
--   Let $\eta\in(\frac12,1]$, $\bar n>0$ and $R<g(\eta\bar n)-g((1-\eta)\bar n)$, the energy-constrained quantum capacity $C_Q(N,\bar n)$ (14) of the pure-loss channel, $g(x)=(x+1)\log_2(x+1)-x\log_2x$. Then there is a prime $d>\bar n$ such that, for the truncated input $|\gamma^{(\bar n)}\rangle$ and its output $\sigma_{AB}$ through the pure-loss channel (a PDPC by Lemma 3):
--   1. $-H(A|B)_\sigma>R$;
--   2. the mean photon number of each channel input is $\sum_{k<d}kp_k=\bar n-\frac{dr^d}{1-r^d}$, and $\bar n-\frac{dr^d}{1-r^d}\le\bar n$ ($r=\bar n/(\bar n+1)$), so the energy constraint holds;
--   3. for this fixed $d$ and every $0<\beta<\frac12$, the codes of Theorem 2 have net rate $(|\bar A|-|\underline A|)\log_2d/m\to-H(A|B)_\sigma$ as $m=2^n\to\infty$; successive-cancellation decoders exist for every $m$; and for every choice of them the output fidelity with the maximally entangled state tends to $1$.
--
--   Thus every rate below $C_Q(N,\bar n)$ is achievable; the limit $m\to\infty$ is taken at fixed $d$.
--
--   Differences from the source:
--   - reading: "R < C_Q(N, n̄)" → R < g(η n̄) − g((1−η) n̄); reason: C_Q(N, n̄) is the value (14) quoted from [33, 34] for 1/2 < η ≤ 1; the operational capacity theorem is not restated
--   - reading: "every rate below C_Q(N, n̄) is achievable" → the clauses 1-3: a prime d > n̄ with −H(A|B)_σ > R, the energy identity and bound, net rate → −H(A|B)_σ and fidelity → 1 for every choice of SC decoders; reason: this is the paper's argument spelled out: achievability by its scheme with forward classical communication and the consumed pairs subtracted in the net rate
--   - reading: pure-loss amplitudes |α_{n,ℓ}|² → the real nonnegative beam-splitter amplitudes; the truncated channel is the PDPC with coefficients alphaTrunc; reason: as in Lemma 3; the page fixes only the moduli
--   - reading: "m → ∞" → Tendsto over n with m = 2^n; reason: m is a power of 2 (Sec. 4.1)
-- source:
--   Mandal, Piveteau, Pfister, Renes, Efficient capacity-achieving entanglement generation with application to pure-loss Bosonic channels, arXiv:2610.03674v1, Pure-loss capacity achievability (Sec. 4.8, p. 14), p. 14

import Mathlib
import Definitions.hex_2f.hex_e3.Def_PDPCPolar_Basic
import Definitions.hex_c6.hex_d4.Def_PDPCPolar_PDPC
import Definitions.hex_b5.hex_f9.Def_PDPCPolar_EACSS
import Definitions.hex_97.hex_c2.Def_PDPCPolar_LOCC
import Definitions.hex_70.hex_76.Def_PDPCPolar_Polar
import Definitions.hex_0f.hex_fa.Def_PDPCPolar_PureLoss

open Matrix Filter Topology
open scoped ComplexOrder

namespace PDPCPolar

/-- arXiv:2610.03674v1, Sec. 4.8, p. 14: the scheme achieves the energy-constrained capacity of the
pure-loss channel. Let `η ∈ (1/2, 1]`, `n̄ > 0` and `R < g(ηn̄) − g((1−η)n̄)` (the value (14) of
`C_Q(N, n̄)`). Then there is a prime `d > n̄` such that the truncated input `|γ^{(n̄)}⟩` gives
`−H(A|B)_σ > R`; the mean photon number of each channel input is `n̄ − d r^d/(1 − r^d) ≤ n̄`
(`r = n̄/(n̄+1)`); and for this fixed `d` and every `0 < β < 1/2` the Theorem 2 codes have net rate
converging to `−H(A|B)_σ` and, with successive-cancellation decoders (which exist), output fidelity
tending to `1` as `m = 2^n → ∞`. -/
theorem pureLoss_capacity_achievable (η nbar R : ℝ) (hη : 1 / 2 < η) (hη1 : η ≤ 1)
    (hn : 0 < nbar) (hR : R < gfun (η * nbar) - gfun ((1 - η) * nbar)) :
    ∃ (d : ℕ) (_ : Fact d.Prime), nbar < d ∧
      R < negCondEnt (sigmaTrunc η nbar d) ∧
      ∑ k : ZMod d, (k.val : ℝ) * pTrunc nbar d k =
        nbar - d * rLoss nbar ^ d / (1 - rLoss nbar ^ d) ∧
      nbar - d * rLoss nbar ^ d / (1 - rLoss nbar ^ d) ≤ nbar ∧
      ∀ β : ℝ, 0 < β → β < 1 / 2 →
        Tendsto (fun n : ℕ => polarRate n (alphaTrunc η d) (pTrunc nbar d) β) atTop
          (𝓝 (negCondEnt (sigmaTrunc η nbar d))) ∧
        (∃ (dec : (n : ℕ) → AmpDecRule n (alphaTrunc η d) (pTrunc nbar d) β)
            (Pm : (n : ℕ) → PhaseMeasFamily d n),
          ∀ n, IsSCAmp n (alphaTrunc η d) (pTrunc nbar d) β (dec n) ∧
            IsOptPhaseProj n (alphaTrunc η d) (pTrunc nbar d) β (Pm n)) ∧
        ∀ (dec : (n : ℕ) → AmpDecRule n (alphaTrunc η d) (pTrunc nbar d) β)
          (Pm : (n : ℕ) → PhaseMeasFamily d n),
          (∀ n, IsSCAmp n (alphaTrunc η d) (pTrunc nbar d) β (dec n)) →
          (∀ n, IsOptPhaseProj n (alphaTrunc η d) (pTrunc nbar d) β (Pm n)) →
          Tendsto (fun n : ℕ => scFid n (alphaTrunc η d) (pTrunc nbar d) β (dec n) (Pm n)) atTop
            (𝓝 1) := by sorry

end PDPCPolar
