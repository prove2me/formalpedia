-- Prove2me | Theorems.hex_34.hex_e2.Thm_AntiSymCheap_corollary_2
-- name    : AntiSymCheap.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:09.806471+00:00
-- url     : https://prove2.me/theorems/34e2c5aa-b816-51c5-9ed5-3d2cb8e42d19
-- title:
--   Corollary 2: $\Pi^{k+1}_{\rm anti}\Pi^k_{\rm anti}=\Pi^k_{\rm anti}\Pi^{k+1}_{\rm anti}$
-- statement:
--   For all $d$ and $k+1\le n$: $\Pi^{k+1}_{\rm anti}\Pi^k_{\rm anti}=\Pi^k_{\rm anti}\Pi^{k+1}_{\rm anti}$ on $(\mathbb C^d)^{\otimes n}$ (Eq. (5)).
--
--   Differences from the source:
--   - encoding: qudits numbered 1, …, n → qudits numbered 0, …, n−1 (Fin n); reason: Lean convention; every instance is the same
--   - reading: k (range not stated) → every k with k + 1 ≤ n; reason: the projectors act on (ℂ^d)^{⊗n}
-- source:
--   arXiv:2610.06737v1, Corollary 2, p. 7

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic

/-!
# Corollary 2

arXiv:2610.06737v1, Corollary 2, p. 7.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Corollary 2 (p. 7, Eq. (5)): `Π^{k+1}_anti Π^k_anti = Π^k_anti Π^{k+1}_anti` on
`(ℂ^d)^{⊗n}`, `k + 1 ≤ n`. -/
theorem corollary_2 (d n k : ℕ) (hk : k + 1 ≤ n) :
    antiProj d n (k + 1) * antiProj d n k = antiProj d n k * antiProj d n (k + 1) := by sorry

end AntiSymCheap
