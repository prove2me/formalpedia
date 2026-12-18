-- Prove2me | Theorems.hex_07.hex_e9.Thm_SFHeisGap_corollary_1_path
-- name    : SFHeisGap.corollary_1_path
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:35.386476+00:00
-- url     : https://prove2.me/theorems/07e98133-5fc0-5675-a9c5-473524f631b0
-- title:
--   Adiabatic path in the proof of Corollary 1 — $H(s)\in\mathsf{SF}(n)$ with Z-fields $\ge\delta$ and gap $\ge2\delta$, and $|E_1(H)-E_1(H(1))|\le\delta n\le\epsilon/2$
-- statement:
--   Let $H\in\mathsf{SF}(n)$, $n\ge1$, $\epsilon>0$, $\delta=\epsilon/(2n)$ and $H(s)=sH-(1+\delta-s)\sum_{i\in V}Z_i$, $s\in[0,1]$. Then for every $s\in[0,1]$: $H(s)\in\mathsf{SF}(n)$, given by Suzuki-Fisher data whose Z-fields are all at least $1+\delta-s$, $1+\delta-s\ge\delta$, and $E_2(H(s))-E_1(H(s))\ge2\delta$. Moreover $|0^n\rangle$ is a ground state of $H(0)$ ($H(0)|0^n\rangle=E_1(H(0))|0^n\rangle$), and $|E_1(H)-E_1(H(1))|\le\|H-H(1)\|=\delta n\le\epsilon/2$ with $\|\cdot\|$ the operator norm. These are the deterministic facts of the proof of Corollary 1; its claim about a quantum algorithm and its runtime is not stated.
--
--   Differences from the source:
--   - reading: the norm in Eq. (3) is not named → the operator (spectral) norm of the real 2×2 coupling matrix (the ℓ² operator norm, largest singular value); reason: the paper says (3) becomes J^z ≥ max{|J^xx|,|J^yy|} when J^xy = J^yx = 0, which excludes the Frobenius norm; the Comment on p. 4 reduces each edge to J^xy = J^yx = 0 by Z-rotations, under which the reduced diagonal entries are ± the singular values, so (3) must bound the largest singular value
--   - reading: H(s) has positive Z-fields of magnitude at least µ(s) ≥ 1 + δ − s ≥ δ → some Suzuki-Fisher data of H(s) has every Z-field ≥ 1 + δ − s, and 1 + δ − s ≥ δ; reason: the Z-field of H(s) at site i is s µ^z_i + (1 + δ − s) ≥ 1 + δ − s since µ^z_i ≥ 0; the bound is per site
--   - encoding: H ∈ SF(n) → H = D.ham for Suzuki-Fisher data D, with 1 ≤ n; reason: the definition of SF(n); δ = ε/(2n) and E_2 need n ≥ 1
--   - encoding: E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}, the eigenvalues of H → eigE H k: the k-th entry of the roots of the characteristic polynomial (with multiplicity, real parts) sorted increasingly; reason: H is Hermitian, so its characteristic roots are real and counted with multiplicity; same values
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Adiabatic path in the proof of Corollary 1, pp. 2-3 (H(s) defined on p. 2; the claims on p. 3)

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Adiabatic path in the proof of Corollary 1** (arXiv:2607.14401v1, pp. 2-3). Let
`H ∈ SF(n)`, `n ≥ 1`, `ε > 0`, `δ = ε/(2n)` and `H(s) = sH − (1 + δ − s) ∑_{i ∈ V} Z_i` for
`s ∈ [0, 1]`. Then for every `s ∈ [0, 1]`: `H(s) ∈ SF(n)`, with every Z-field of `H(s)` at least
`1 + δ − s ≥ δ`, and `E_2(H(s)) − E_1(H(s)) ≥ 2δ`. Moreover `|0^n⟩` is a ground state of `H(0)`,
and (Weyl) `|E_1(H) − E_1(H(1))| ≤ ‖H − H(1)‖ = δn ≤ ε/2` (`‖·‖` the operator norm). Only the
deterministic facts of the proof are stated; the adiabatic runtime of Corollary 1 is not. -/
theorem corollary_1_path {n : ℕ} (hn : 1 ≤ n) (D : HeisData n) (hD : D.IsSF) (ε : ℝ)
    (hε : 0 < ε) :
    let δ : ℝ := ε / (2 * n)
    let Hs : ℝ → QOp n := fun s => (s : ℂ) • D.ham - ((1 + δ - s : ℝ) : ℂ) • sumZ n
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      (∃ D' : HeisData n, D'.IsSF ∧ D'.ham = Hs s ∧ ∀ i, 1 + δ - s ≤ D'.μz i) ∧
        δ ≤ 1 + δ - s ∧ 2 * δ ≤ eigE (Hs s) 2 - eigE (Hs s) 1) ∧
      (Hs 0) *ᵥ ket0 n = (eigE (Hs 0) 1 : ℂ) • ket0 n ∧
      |eigE D.ham 1 - eigE (Hs 1) 1| ≤ opNorm (D.ham - Hs 1) ∧
      opNorm (D.ham - Hs 1) = δ * n ∧ δ * n ≤ ε / 2 := by sorry

end SFHeisGap
