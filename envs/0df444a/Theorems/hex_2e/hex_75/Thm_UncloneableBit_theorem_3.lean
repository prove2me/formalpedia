-- Prove2me | Theorems.hex_2e.hex_75.Thm_UncloneableBit_theorem_3
-- name    : UncloneableBit.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:59:01.27566+00:00
-- url     : https://prove2.me/theorems/2e75c951-f334-504d-93fe-bbbabf07233a
-- title:
--   Theorem 3: symmetric unitarily-invariant cloning attacks are $\varepsilon$-optimal on $Q_{\mathcal U(d),2}$
-- statement:
--   For every even $d=2k\ge2$ and every $\varepsilon>0$ there is a symmetric unitarily-invariant cloning attack $A$ for $Q_{\mathcal U(d),2}$ with $\mathfrak c(Q_{\mathcal U(d),2},A)\ge\mathfrak c(Q_{\mathcal U(d),2})-\varepsilon$: Bob and Charlie hold the same $\mathbb C^b$, and there is one continuous unitary representation $\pi$ of $\mathcal U(d)$ on $\mathbb C^b$ and one family $\{B^I_x\}$ with $B^U_x=C^U_x=\pi(U)B^I_x\pi(U)^\dagger$.
--
--   Differences from the source:
--   - encoding: d ∈ ℕ even, H_A = ℂ² ⊗ ℂ^{d/2} (register {0,1} × [d/2]) → d = 2k with k ≥ 1, H_A indexed by Fin 2 × Fin k; reason: Definition 1's register; d = 0 is excluded because σ_x = (2/d)|x⟩⟨x| ⊗ I is undefined there
--   - reading: symmetric unitarily-invariant attack, parametrised (H_B, {B^I_x}, π_B, Φ) (Definition 2, p. 6) → Bob and Charlie on the same Fin b, same representation π and same reference measurement B^I_x = C^I_x; nothing on Φ; reason: the parametrisation names one space, one measurement and one representation for both parties
--   - reading: a (symmetric unitarily-invariant) cloning attack; the proof builds attacks on L²(U(d)) ⊗ H_B → a finite-dimensional attack on Fin b; reason: registers are finite and Hilbert spaces finite-dimensional throughout (p. 22), as in the definition of c(Q)
--   - encoding: c(Q) = sup_A c(Q, A) → sSup of the success probabilities of all attacks on Fin b, Fin c, b, c ∈ ℕ; reason: the set is nonempty and contained in [0, 1] (the trace terms are probabilities), so sSup is the true supremum
--   - encoding: POVMs {B^k_x}, {C^k_x} for each key k, and c(Q) the supremum over all cloning attacks → POVM families with entrywise measurable key dependence (fields of CloningAttack), and c(Q) the supremum over such attacks; reason: Eq. (2) integrates k ↦ Tr[(B^k_x ⊗ C^k_x)Φ(σ^k_x)], which needs measurability, and the proof of Lemma 2 (p. 6) takes the near-optimal attack with measurable key dependence
-- source:
--   Bhattacharyya, Broadbent and Culf, arXiv:2603.08916v2, Theorem 3, p. 7

import Mathlib
import Definitions.hex_3c.hex_b6.Def_UncloneableBit_Cloning

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MeasureTheory

namespace UncloneableBit

/-- Theorem 3, arXiv:2603.08916v2, p. 7: for all `ε > 0` there is a symmetric unitarily-invariant
cloning attack `A` for `Q_{U(d),2}` (`d = 2k`) with `c(Q_{U(d),2}, A) ≥ c(Q_{U(d),2}) − ε`.
Symmetric: Bob and Charlie share the register `ℂ^b`, the representation `π` and the reference
measurement `B^I_x = C^I_x`. The attack is finite-dimensional (p. 22). -/
theorem theorem_3 (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (att : CloningAttack (haarQECM k) (Fin b) (Fin b)),
      att.IsSymmetricUnitarilyInvariant ∧ cloningValue (haarQECM k) - ε ≤ successProb att := by sorry

end UncloneableBit
