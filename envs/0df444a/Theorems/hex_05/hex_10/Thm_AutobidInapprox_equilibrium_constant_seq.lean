-- Prove2me | Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq
-- name    : AutobidInapprox.equilibrium_constant_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:06:25.963831+00:00
-- url     : https://prove2.me/theorems/05102d25-6b88-5e30-b7d9-1fdc6bf6aadb
-- title:
--   An autobidding equilibrium is a second-price sequence
-- statement:
--   This is the completeness step in the proof of Theorem 4.5 (p. 33): the autobidding equilibrium produced by the reduction "in particular satisfies the preconditions of Definition 4.1". Repeating an equilibrium in every round gives a valid second-price sequence that achieves the equilibrium's revenue and welfare.
--
--   Consider an autobidding instance with at least one autobidder, no reserve prices and no signals. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium (Definition 2.1). Fix a number of rounds $T\ge 1$ and a slack $\beta\ge 0$, and consider the constant sequence
--   $$\boldsymbol m^{(t)}=\boldsymbol m,\qquad \boldsymbol x^{(t)}=\boldsymbol x,\qquad t=1,\dots,T .$$
--   Then:
--
--   1. it is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1);
--
--   2. its average revenue equals the revenue of the equilibrium:
--   $$\frac1T\sum_{t=1}^{T}\mathrm{Revenue}(\boldsymbol m^{(t)})=\mathrm{Revenue}(\boldsymbol m);$$
--
--   3. its average welfare equals the welfare of the equilibrium.
--
--   Without reserve prices, an equilibrium allocates every item fully, and the price a winner pays is the highest competing bid. The per-round conditions and the RoS constraint of Definition 4.1 then follow from those of the equilibrium, with zero slack. In the proof of Theorem 4.5, this turns the completeness of the equilibrium reduction, $\mathrm{Revenue}(\boldsymbol m)\ge\mathrm{OPT}(\mathcal C)$, into the YES case for sequences.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5, p. 33 ('there is an autobidding equilibrium (m, x), which in particular satisfies the preconditions of Definition 4.1, such that Revenue(m) >= OPT(C)'); Definitions 2.1 and 4.1

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **An autobidding equilibrium is a second-price sequence** (arXiv:2602.09110v1, proof of
Theorem 4.5, p. 33: "an autobidding equilibrium `(m, x)`, which in particular satisfies the
preconditions of Definition 4.1"). On an instance with at least one
autobidder and without reserve prices, repeating an equilibrium
`(m, x)` for `T ≥ 1` rounds gives a second-price sequence satisfying the `β`-approximate
time-average RoS constraints for every `β ≥ 0`, whose average revenue and average welfare equal the
revenue and welfare of the equilibrium. -/
theorem equilibrium_constant_seq {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hNR : I.NoReserve) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β) :
    I.IsSecondPriceSeq T β (fun _ => m) (fun _ => x) ∧
      I.seqRevenue T (fun _ => m) (fun _ => x) = I.revenue m x ∧
      I.seqWelfare T (fun _ => x) = I.welfare x := by
  sorry

end AutobidInapprox
