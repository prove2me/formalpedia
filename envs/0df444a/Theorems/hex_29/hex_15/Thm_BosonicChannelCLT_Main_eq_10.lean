-- Prove2me | Theorems.hex_29.hex_15.Thm_BosonicChannelCLT_Main_eq_10
-- name    : BosonicChannelCLT.Main.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:36:58.880919+00:00
-- url     : https://prove2.me/theorems/291509ca-e453-56a9-99a4-7e0cf4c3de51
-- title:
--   Eq. (10) — symmetric convolution of a replacement channel
-- statement:
--   Let $\rho$ be a single-mode state and $\mathcal N_\rho(T)=\operatorname{Tr}[T]\rho$ the replacement channel. For every $n\ge1$ and every trace-class $T$,
--   $$\mathcal N_\rho^{\boxplus n}(T)=\operatorname{Tr}[T]\,\rho^{\boxplus n},\qquad \rho^{\boxplus n}=\operatorname{Tr}_{\neg1}[U_n\rho^{\otimes n}U_n^\dagger].$$
--
--   So the channel convolution reduces to the state convolution on replacement channels. The Cushen–Hudson theorem is recovered from Theorem 1 through this identity.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Eq. (10), p. 4

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Eq. (10)** (arXiv:2605.16782v1, Eq. (10), p. 4). The symmetric convolution of the
replacement channel `N_ρ(T) = Tr[T] ρ` is the replacement channel with output `ρ^{⊞n}`:
`N_ρ^{⊞n}(T) = Tr[T] ρ^{⊞n}` for every trace-class `T` and `n ≥ 1`. -/
theorem eq_10 (ρ : Matrix ℕ ℕ ℂ) (hρ : IsState ρ) (n : ℕ) (hn : 0 < n) :
    ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T → symConv (replaceCh ρ) n T = trace T • stateConv ρ n := by sorry

end BosonicChannelCLT.Main
