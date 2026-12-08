-- Prove2me | Theorems.hex_0b.hex_43.Thm_GibbsBlockSep_lemma_A1
-- name    : GibbsBlockSep.lemma_A1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:31:56.882612+00:00
-- url     : https://prove2.me/theorems/0b436c52-962b-5567-88d5-5a7ce3177703
-- title:
--   Lemma A1 — staircases of QPIs with decay $1/112$ are separable over the blocks $[k_{j-1}+1,k_j]$, $\omega^{(\nu)}_j\succeq64^{k_{j-1}-k_j}\mathbb 1$
-- statement:
--   On a ring of $N$ qubits, let $1=k_0<k_1<\cdots<k_{n-1}<k_n=N+1$ with $n\ge1$. Let $X_0$ be a QPI with decay $1/112$ anchored at $k_0=1$ whose windows are periodic. For $1\le j\le n-1$, let $X_j$ be a QPI with decay $1/112$ anchored at $k_j$ and supported on $[k_{j-1}+1,N]$. Then
--   $$Y:=(X_{n-1}\cdots X_0)(X_{n-1}\cdots X_0)^\dagger=\sum_\nu w_\nu\,\omega^{(\nu)}_1\otimes\cdots\otimes\omega^{(\nu)}_n$$
--   with:
--   * finitely many weights $w_\nu\ge0$;
--   * $\omega^{(\nu)}_j$ product density matrices with unit trace on the block $[k_{j-1}+1,k_j]$ (the last block $[k_{n-1}+1,N]\cup\{1\}$ contains site $1\equiv N+1$);
--   * $\omega^{(\nu)}_j\succeq64^{k_{j-1}-k_j}\mathbb 1$.
--
--   Differences from the source:
--   - reading: X_j (j ≥ 1) "supported on [k_{j−1}+1, N]"; "for X_0 we allow periodic boundary conditions in the decay" → X_0: IsQPI (cyclic windows) anchored at 1; X_j, j ≥ 1: IsQPIChainIn with every term F_ℓ supported in the non-wrapping window [k_j − ⌊ℓ/2⌋, k_j + ⌈ℓ/2⌉ − 1] ∩ [k_{j−1}+1, N]; reason: only X_0 is said to wrap; the support statement restricts every term of X_j to [k_{j−1}+1, N]
--   - encoding: ω^{(ν)}_j product density matrices on block j, ω^{(ν)}_j ⪰ 64^{k_{j−1}−k_j}1 → single-qubit density matrices τ_ν(i) at every site, ω^{(ν)}_j = ⊗_{i ∈ block j} τ_ν(i), the bound stated as ω_j ⊗ 1 ⪰ 64^{k_{j−1}−k_j}1 on the ring, and ⊗_j ω_j = ⊗_i τ_ν(i); reason: a product density matrix is a tensor product of single-qubit density matrices, and the blocks partition the ring
--   - encoding: sites 1, …, N of a ring, labels modulo N → Fin N with label z ↦ index (z − 1) mod N (siteOf); cyclic intervals cyc N a b; reason: Lean convention; the same sites and intervals
-- source:
--   Pilatowsky-Cameo, Styliaris, Bakshi, Malz, One-dimensional quantum Gibbs states in constant circuit depth, arXiv:2609.35973v1, Lemma A1, p. 6

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_db.hex_6e.Def_GibbsBlockSep_Ring
import Definitions.hex_a2.hex_a5.Def_GibbsBlockSep_QPI
import Definitions.hex_15.hex_19.Def_GibbsBlockSep_Hamiltonian
import Definitions.hex_da.hex_0e.Def_GibbsBlockSep_Staircase

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace GibbsBlockSep

open Classical
open ThermalMPSChain

/-- Lemma A1 (arXiv:2609.35973v1, p. 6). On the ring of `N` qubits, let `1 = k_0 < k_1 < ⋯ < k_n = N + 1`,
`X_0` a QPI with decay `1/112` anchored at `1` (cyclic windows), and for `j ≥ 1` `X_j` a QPI with decay
`1/112` anchored at `k_j` supported on `[k_{j-1}+1, N]`. Then
`Y = (X_{n-1}⋯X_0)(X_{n-1}⋯X_0)† = ∑_ν w_ν ω^{(ν)}_1 ⊗ ⋯ ⊗ ω^{(ν)}_n` with `w_ν ≥ 0` and every
`ω^{(ν)}_j` a unit-trace product density matrix on `[k_{j-1}+1, k_j]` with
`ω^{(ν)}_j ⪰ 64^{k_{j-1}-k_j} 1`. -/
theorem lemma_A1 (N n : ℕ) [NeZero N] (hn : 0 < n) (k : ℕ → ℤ) (hk0 : k 0 = 1) (hmono : ∀ j < n, k j < k (j + 1)) (hkn : k n = (N : ℤ) + 1) (X : Fin n → Op N) (hX0 : IsQPI (1 / 112) 1 (X ⟨0, hn⟩)) (hX : ∀ j : Fin n, 1 ≤ j.val → IsQPIChainIn (1 / 112) (k j.val) (k (j.val - 1) + 1) (X j)) :
    ∃ (K : ℕ) (w : Fin K → ℝ) (τ : Fin K → Fin N → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ν, 0 ≤ w ν) ∧
      (∀ ν i, IsQubitState (τ ν i)) ∧
      (∀ ν, ∀ j ∈ Finset.Icc 1 n,
        LoewnerLE ((((64 : ℝ) ^ (k (j - 1) - k j) : ℝ) : ℂ) • (1 : Op N))
          (siteProd (embedOn (blockSet N k j) (τ ν)))) ∧
      stair X * (stair X)ᴴ = ∑ ν, ((w ν : ℝ) : ℂ) • siteProd (τ ν) := by sorry

end GibbsBlockSep
