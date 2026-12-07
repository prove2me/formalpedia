-- Prove2me | Theorems.hex_15.hex_45.Thm_ScroogeSRQC_Main_lemma_3
-- name    : ScroogeSRQC.Main.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:53.798434+00:00
-- url     : https://prove2.me/theorems/1545d2a1-0018-5399-9877-6227b9612d15
-- title:
--   Lemma 3 — the rejection sampler of Definition 3 samples $\mathcal D_\rho$
-- statement:
--   **Lemma 3.** Let $\rho$ be an $n$-qubit mixed stabilizer state. On input $\rho$, the algorithm of Definition 3 — draw a uniformly random $n$-qubit stabilizer state $|\varphi\rangle$, repeat while $\rho|\varphi\rangle=0$, and output $\rho|\varphi\rangle/\|\rho|\varphi\rangle\|$ — samples from the stabilizer Scrooge distribution $\mathcal D_\rho$ defined by $\rho$ (through any stabilizer purification of $\rho$).
--
--   The lemma gives the sampler used in the paper's numerical experiments for $\mathcal D_\rho$.
--
--   Differences from the source:
--   - encoding: the rejection-sampling algorithm → its output law: the law of ρ|φ⟩/‖ρ|φ⟩‖ for |φ⟩ uniform among the stabilizer states with ρ|φ⟩ ≠ 0; reason: the loop terminates with probability one because some stabilizer state has ρ|φ⟩ ≠ 0, and its output law is this conditional law
--   - reading: 'the stabilizer Scrooge distribution defined by ρ' (Definition 2, any purification) → equal to the mission's D_ρ and to D_ρ built from every stabilizer purification; reason: Definition 2 allows any purification
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Appendix C 1, PDF p. 34, Lemma 3 and Definition 3

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- **Lemma 3** (arXiv:2608.12255v1, Appendix C 1, PDF p. 34). On input a mixed stabilizer state
`ρ`, the algorithm of Definition 3 (rejection sampling of a uniformly random stabilizer state
`|φ⟩` until `ρ|φ⟩ ≠ 0`, output `ρ|φ⟩/‖ρ|φ⟩‖`) samples from the stabilizer Scrooge distribution
defined by `ρ` (Definition 2, through any stabilizer purification). -/
theorem lemma_3 {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ)
    (hρ : IsMixedStab ρ) :
    sampler3 ρ = stabScrooge ρ ∧
      ∀ (R : Type) [Fintype R] [DecidableEq R] (Ψ : (Q ⊕ R → Bool) → ℂ),
        IsStabPurification ρ Ψ → sampler3 ρ = stabScroogeOf Ψ := by sorry

end ScroogeSRQC.Main
