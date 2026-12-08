-- Prove2me | Theorems.hex_1f.hex_1d.Thm_UncloneableBit_theorem_17
-- name    : UncloneableBit.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:03.930769+00:00
-- url     : https://prove2.me/theorems/1f1d518e-f143-5c99-a4b8-23ce0a26e376
-- title:
--   Theorem 17 (Security): every cloning attack on $Q_{\mathcal U(d),2}$ succeeds with probability $\le\frac12+Cd^{-1/8}$
-- statement:
--   There is a constant $C$ such that for every even $d=2k\ge2$, all finite dimensions $b$, $c$ of Bob's and Charlie's registers and every cloning attack $A$ on $Q_{\mathcal U(d),2}$ (any channel $\Phi$ and any measurable key-dependent POVMs, with no symmetry, invariance or purity assumed), $\mathfrak c(Q_{\mathcal U(d),2},A)\le\frac12+C\,d^{-1/8}$. Equivalently $\mathfrak c(Q_{\mathcal U(d),2})\le\frac12+Cd^{-1/8}$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - encoding: finite-dimensional registers H_B, H_C (p. 22) → Fin b, Fin c for b, c ∈ ℕ; reason: every finite-dimensional Hilbert space is ℂ^b for some b; all dimensions are quantified
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k → families of POVMs with entrywise measurable key dependence (fields of CloningAttack); reason: the proof of Lemma 2 (p. 6) requires measurability, and it makes the integral of Eq. (2) the intended one
--   - reading: O(·) with f = O(g) iff lim f/g < ∞ (p. 22) → an explicit constant uniform in d, for all even d ≥ 2; reason: the limit is read as a limsup (f ≤ C g eventually); for d-indexed bounded quantities 'eventually' and 'for all d ≥ 2' agree after enlarging the constant
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Theorem 17, p. 16

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Theorem 17 (Security), arXiv:2603.08916v2, p. 16: the success probability of any cloning
attack on `Q_{U(d),2}` is `1/2 + O(1/d^{1/8})`. There is one constant `C` such that for every
even `d = 2k ≥ 2`, all finite dimensions `b`, `c` of Bob's and Charlie's registers and every
cloning attack `A` (any channel, any measurable key-dependent POVMs),
`c(Q_{U(d),2}, A) ≤ 1/2 + C d^{-1/8}`. -/
theorem theorem_17 :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ (b c : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin c)),
      successProb att ≤ 1 / 2 + C * ((2 * k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) := by sorry

end UncloneableBit
