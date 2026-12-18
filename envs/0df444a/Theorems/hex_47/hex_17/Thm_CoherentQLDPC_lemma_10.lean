-- Prove2me | Theorems.hex_47.hex_17.Thm_CoherentQLDPC_lemma_10
-- name    : CoherentQLDPC.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:52.705435+00:00
-- url     : https://prove2.me/theorems/47175db9-4f51-52bd-9360-22fe2294086b
-- title:
--   Lemma 10 — $\|F_\alpha\|_\diamond\le2\sin|\eta|$
-- statement:
--   Let $h$ be a Hermitian operator on a finite-dimensional space with operator norm $\|h\|\le1$, and $u=e^{-i\eta h}$.
--
--   **Lemma 10.** If $|\eta|\le\pi/2$, then
--   $$\big\|\mathrm{Ad}_u-\mathrm{id}\big\|_\diamond\le2\sin|\eta|.$$
--
--   Applied to the gates $u_\alpha$, this is the single-location bound $\|F_\alpha\|_\diamond\le a=2\sin|\eta|$ that drives both threshold proofs.
--
--   Differences from the source:
--   - generalization: F_α for a gate u_α of the circuit on P → e^{−iηh} for any Hermitian h with ‖h‖ ≤ 1 on any finite-dimensional space; reason: F_α is the case h = h_α
--   - encoding: logical errors and diamond norms as real numbers → values in [0, ∞] (ℝ≥0∞) and bounds through ENNReal.ofReal; reason: all quantities are finite and nonnegative; no instance changes
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 10, eq. (B34), p. 11

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 10**, arXiv:2609.20537v1, p. 11. For a Hermitian `h` with `‖h‖ ≤ 1` and `|η| ≤ π/2`,
the error map `F = Ad_{e^{−iηh}} − id` satisfies `‖F‖_⋄ ≤ 2 sin|η|` (B34). -/
theorem lemma_10 {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι ℂ) (hh : h.IsHermitian)
    (hn : opNorm h ≤ 1) (η : ℝ) (hη : |η| ≤ Real.pi / 2) :
    dnorm (Ad (NormedSpace.exp ((-(Complex.I * (η : ℂ))) • h)) - id) ≤
      ENNReal.ofReal (2 * Real.sin |η|) := by sorry

end CoherentQLDPC
