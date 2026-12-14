-- Prove2me | Theorems.hex_03.hex_0b.Thm_AutLimits_fact_15
-- name    : AutLimits.fact_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:20:45.364368+00:00
-- url     : https://prove2.me/theorems/030beab3-47dd-5386-acdc-aba25f8fbca2
-- title:
--   Fact 15 (p. 63) — Largeness of the Siegel parabolic
-- statement:
--   **Fact 15** (arXiv:2609.19250v1, p. 63). For every k ≥ 1, P(2k,F2) is a proper subgroup of Sp(2k,F2) with |P(2k,F2)|³ ≥ |Sp(2k,F2)| (Definition 42).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source: none.
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Fact 15, p. 63

import Mathlib
import Definitions.hex_6b.hex_e6.Def_AutLimits_Aschbacher

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Fact 15** (largeness of the Siegel parabolic; arXiv:2609.19250v1, p. 63). `P(2k, F₂)` is a
large subgroup of `Sp(2k, F₂)` for all `k ≥ 1`: a proper subgroup with
`|P(2k, F₂)|³ ≥ |Sp(2k, F₂)|`. -/
theorem fact_15 (k : ℕ) (hk : 1 ≤ k) : IsLarge (P (Fin k)) := by sorry

end AutLimits
