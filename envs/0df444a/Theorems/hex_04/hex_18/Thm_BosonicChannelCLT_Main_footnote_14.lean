-- Prove2me | Theorems.hex_04.hex_18.Thm_BosonicChannelCLT_Main_footnote_14
-- name    : BosonicChannelCLT.Main.footnote_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:03.095439+00:00
-- url     : https://prove2.me/theorems/0418ed95-a750-53e6-9817-2e200731da4b
-- title:
--   Footnote [14] — $\mathcal N^{\boxplus(n_1n_2)}=(\mathcal N^{\boxplus n_1})^{\boxplus n_2}$
-- statement:
--   For every single-mode channel $\mathcal N$, all $n_1,n_2\ge1$ and every trace-class $T$,
--   $$\mathcal N^{\boxplus(n_1n_2)}(T)=\big(\mathcal N^{\boxplus n_1}\big)^{\boxplus n_2}(T).$$
--
--   The proof of Corollary 3 uses this with $n_1=2^k$, $n_2=2$ in its induction over dyadic convolutions.
--
--   Differences from the source:
--   - encoding: single-mode Hilbert space H ≅ L²(ℝ), trace-class operators T(H), trace norm Tr√(T†T) → operators as Fock-basis matrices on ℓ²(ℕ); trace norm = supremum of trace norms of finite compressions; traces against a, a†, x, p, a†a as their Fock-basis series; reason: unitarily equivalent model (Hermite functions); the compression supremum equals Tr√(T†T) and is finite exactly on trace-class operators
--   - encoding: N^{⊞n} built from the n-beam splitter U_n of Eq. (6) and N^{⊗n} → symConv N n uses a chosen unitary U with U(⊗D_{z_j})U† = D_{V_n z} and a chosen channel P with P(⊗T_j) = ⊗N(T_j); reason: Eq. (6) fixes U_n up to a global phase, which cancels in Eq. (7); N^{⊗n} is unique on trace-class operators
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, footnote [14], p. 6

import Mathlib
import Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
import Definitions.hex_49.hex_fc.Def_BosonicChannelCLT_Main_Fock
import Definitions.hex_d6.hex_93.Def_BosonicChannelCLT_Main_Convolution
import Definitions.hex_53.hex_78.Def_BosonicChannelCLT_Main_Channels
open scoped ENNReal ComplexConjugate ComplexOrder
open Filter Topology MeasureTheory

namespace BosonicChannelCLT.Main

/-- **Footnote [14]** (arXiv:2605.16782v1, footnote [14], p. 6). For every channel `N` and all
`n₁, n₂ ≥ 1`, `N^{⊞(n₁n₂)} = (N^{⊞n₁})^{⊞n₂}` on trace-class operators. -/
theorem footnote_14 (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (hN : IsChannel N) (n₁ n₂ : ℕ)
    (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    ∀ T : Matrix ℕ ℕ ℂ, IsTraceClass T →
      symConv N (n₁ * n₂) T = symConv (symConv N n₁) n₂ T := by sorry

end BosonicChannelCLT.Main
