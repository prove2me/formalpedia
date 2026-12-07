-- Prove2me | Theorems.hex_10.hex_4e.Thm_BosonicChannelCLT_Main_eq_33_35
-- name    : BosonicChannelCLT.Main.eq_33_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:08.238487+00:00
-- url     : https://prove2.me/theorems/104e8041-d253-55f5-9190-19bbee597eac
-- title:
--   Eqs. (33)–(35) — limit of $\chi_{\mathcal N^{\boxplus n}(|\alpha\rangle\langle\alpha|)}$ (corrected: $t$ and $s$ interchanged in (33))
-- statement:
--   Let $\mathcal N$ satisfy the hypotheses of Theorem 1. Set
--   $$t=\operatorname{Tr}[\mathcal N(|1\rangle\langle0|)a],\quad s=\operatorname{Tr}[\mathcal N(|0\rangle\langle1|)a],\quad G=\operatorname{Tr}[\mathcal N(|0\rangle\langle0|)a^{\dagger2}],\quad H=\operatorname{Tr}[\mathcal N(|0\rangle\langle0|)(2a^\dagger a+1)].$$
--   Then for all $\alpha,z\in\mathbb C$:
--
--   1. as $n\to\infty$,
--   $$\chi_{\mathcal N^{\boxplus n}(|\alpha\rangle\langle\alpha|)}(z)\longrightarrow\exp\Big(\frac{z^2G-|z|^2H+\bar z^2\bar G}{2}+z(\alpha\bar s+\bar\alpha\bar t)-\bar z(\alpha t+\bar\alpha s)\Big);$$
--   2. the limit equals $\chi_{\mathcal N_G(|\alpha\rangle\langle\alpha|)}(z)$ for every Gaussian channel $\mathcal N_G$ with the matrices $X$, $Y$ of Eq. (13).
--
--   This is the pointwise convergence of characteristic functions that the SWOT lemma upgrades to trace-norm convergence in the proof of Theorem 1.
--
--   **Formalization Note** In the corrected exponent, (13) agrees with the limit; the identity check ($X=I$, $Y=0$) passes. The correction does not affect Theorem 1.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
--   - correction: Eq. (33) exponent z(αt* + α*s*) − z̄(αs + α*t) → z(α s̄ + ᾱ t̄) − z̄(α t + ᾱ s), with t, s as in (34); reason: the printed form interchanges t and s; Eq. (28) and the first line of (32) pair α with N(|1⟩⟨0|), and Tr[N(|1⟩⟨0|)a†] = s̄. Counterexample to the printed form: N = id gives t = 1, s = 0, G = 0, H = 1 and the printed limit exp(−|z|²/2 + zα − z̄ᾱ) ≠ χ_{|α⟩⟨α|}(z) = exp(−|z|²/2 + zᾱ − z̄α)
--   - encoding: N_G the Gaussian channel with parameters (13) → every channel satisfying the Gaussian characteristic-function law with (gaussX N, gaussY N); reason: such a channel is unique on trace-class inputs; Theorem 1 asserts its existence
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Eqs. (32)–(35), p. 8

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Eqs. (33)–(35)** (arXiv:2605.16782v1, Eqs. (33)–(35), p. 8; corrected). Under the hypotheses
of Theorem 1, with `t = Tr[N(|1⟩⟨0|) a]`, `s = Tr[N(|0⟩⟨1|) a]`, `G = Tr[N(|0⟩⟨0|) a†²]`,
`H = Tr[N(|0⟩⟨0|)(2a†a + 1)]`, for all `α, z ∈ ℂ`:
`χ_{N^{⊞n}(|α⟩⟨α|)}(z) → exp((z²G − |z|²H + z̄²Ḡ)/2 + z(αs̄ + ᾱt̄) − z̄(αt + ᾱs))`, and this limit is
`χ_{N_G(|α⟩⟨α|)}(z)` for the Gaussian channel `N_G` with the matrices of Eq. (13). -/
theorem eq_33_35 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (hN : CLTHypotheses N) (α z : ℂ) :
    let t := trA (N (ketBra 1 0))
    let s := trA (N (ketBra 0 1))
    let G := trAd2 (N vac)
    let H := 2 * trNum (N vac) + trace (N vac)
    let lim := Complex.exp ((z ^ 2 * G - ((‖z‖ ^ 2 : ℝ) : ℂ) * H + conj z ^ 2 * conj G) / 2 +
      z * (α * conj s + conj α * conj t) - conj z * (α * t + conj α * s))
    Tendsto (fun n : ℕ => chi (symConv N n (coh α)) z) atTop (𝓝 lim) ∧
    ∀ NG : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ, IsGaussianChannelWith (gaussX N) (gaussY N) NG →
      chi (NG (coh α)) z = lim := by sorry

end BosonicChannelCLT.Main
