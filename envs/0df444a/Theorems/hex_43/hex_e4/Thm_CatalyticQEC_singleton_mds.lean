-- Prove2me | Theorems.hex_43.hex_e4.Thm_CatalyticQEC_singleton_mds
-- name    : CatalyticQEC.singleton_mds
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:04.335592+00:00
-- url     : https://prove2.me/theorems/43e4d8cd-b8f5-56c1-ae65-ad2f702224a8
-- title:
--   Singleton-saturating EAQEC codes from MDS codes (Sec. 6, p. 24) — an [n, k, d]₄ MDS code gives an [[n, 2k−n+c, d; c]] code with n − K + c = 2(d − 1)
-- statement:
--   Let $\mathcal C$ be an $\mathbb F_4$-linear $[n,k,d]_4$ code with $n-k=d-1$. Then for some $c\ge0$ the symplectic code $C=\gamma(\mathcal C)$ is a non-degenerate $[[n,K,d;c]]$ code with $K=2k-n+c$ (every nonzero $u\in C$ has weight $\ge d$ and some has weight $d$), and $n-K+c=2(d-1)$: it saturates the EA quantum Singleton bound.
--
--   Differences from the source:
--   - reading: "implies an [[n, 2k − n + c, d; c]] EAQEC code saturating the quantum Singleton bound" → for some c, C = span γ(code) has parameters (n, 2k − n + c, c), non-degenerate minimum weight exactly d, and n − K + c = 2(d − 1); reason: the code is the one of Proposition 3.1 (symplectic-code convention of Sec. 2.4)
--   - encoding: [n, k, d]_4 code → Cq : Submodule F4 (Fin n → F4), finrank k, IsMinDist4 Cq d (minimum distance exactly d); reason: the zero code has no minimum distance and is excluded by "[n, k, d]_4"
--   - encoding: F4 = {0, 1, ω, ω̄} with the tables of pp. 17-18, γ by its table → F4 = GaloisField 2 2, ω a root of x²+x+1, ω̄ = ω², γ(a) = (Tr(ωa) | Tr(ω̄a)), Tr a = a + a²; reason: the formula reproduces the table of γ on p. 17 (0→00, ω̄→01, 1→11, ω→10); either root of x²+x+1 gives an isomorphic presentation
-- source:
--   arXiv:quant-ph/0608027v2, Singleton-saturating EAQEC codes from MDS codes (Sec. 6, p. 24), p. 24

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_07.hex_15.Def_CatalyticQEC_F4

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Sec. 6, Singleton-saturating codes from MDS codes (p. 24).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Singleton-saturating EAQEC codes from MDS codes** (Sec. 6, p. 24). An `[n, k, d]₄` code saturating the
classical Singleton bound (`n - k = d - 1`) gives, for some `c ≥ 0`, a non-degenerate
`[[n, 2k - n + c, d; c]]` code `C = γ(code)` saturating the EA quantum Singleton bound,
`n - (2k - n + c) + c = 2(d - 1)`. -/
theorem singleton_mds {n k d : ℕ} (Cq : Submodule F4 (Fin n → F4)) (hk : Module.finrank F4 Cq = k)
    (hd : IsMinDist4 Cq d) (hmds : (n : ℤ) - k = d - 1) :
    ∃ (c K : ℕ) (C : Submodule (ZMod 2) (SympVec (Fin n))),
      C = Submodule.span (ZMod 2) (gammaVec '' (Cq : Set (Fin n → F4))) ∧
      (K : ℤ) = 2 * k - n + c ∧ IsCodeParams n K c C ∧ IsNondegDist C d ∧
      (∃ u ∈ C, u ≠ 0 ∧ wt u = d) ∧ (n : ℤ) - K + c = 2 * ((d : ℤ) - 1) := by sorry

end CatalyticQEC
