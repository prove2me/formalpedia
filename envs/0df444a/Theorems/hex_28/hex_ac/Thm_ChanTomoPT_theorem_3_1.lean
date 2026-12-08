-- Prove2me | Theorems.hex_28.hex_ac.Thm_ChanTomoPT_theorem_3_1
-- name    : ChanTomoPT.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:00.706406+00:00
-- url     : https://prove2.me/theorems/28acff36-e69d-5b26-ab43-b0265b285dda
-- title:
--   Theorem 3.1 — parallel testers for isometries simulate testers for channels
-- statement:
--   Let $d_1,d_2,r$ be positive integers with $rd_2\ge d_1$. For every parallel tester $\{T_i\}$ making $n$ queries to an unknown isometry $V\in\mathbf{ISO}_{d_1,rd_2}$ and producing $i$ with probability $P_i(V)$ there is a parallel tester $\{\widetilde T_i\}\cup\{\widetilde T_\perp\}$ making $n$ queries to an unknown $\mathcal E\in\mathbf{QChan}^r_{d_1,d_2}$ and producing $i$ with probability $\mathbb E_{V\sim\mathrm{Dilation}^r(\mathcal E)}[P_i(V)]$.
--
--   Differences from the source:
--   - encoding: extra outcome ⊥ → outcome type Option ι with none = ⊥; reason: Lean encoding
--   - reading: dilation V0 defining the Haar law on Dilation^r(E) fixed arbitrarily → stated for every dilation V0 defining the Haar law on Dilation^r(E); reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Theorem 3.1, p. 19

import Mathlib
import Definitions.hex_4d.hex_59.Def_ChanTomoPT_Tester
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Theorem 3.1** (arXiv:2604.17369v2, Theorem 3.1, p. 19). Let `d1, d2, r` be positive integers
with `r d2 ≥ d1`. For every parallel tester `{Tᵢ}` making `n` queries to an unknown isometry
`V ∈ ISO_{d1, r d2}` and producing `i` with probability `Pᵢ(V)`, there is a parallel tester
`{T̃ᵢ}ᵢ ∪ {T̃_⊥}` (outcome type `Option ι`, `none = ⊥`) making `n` queries to an unknown channel
`E ∈ QChan^r_{d1,d2}` and producing `i` with probability `E_{V∼Dilation^r(E)}[Pᵢ(V)]`.

The new tester is chosen before the channel: it depends only on `{Tᵢ}`. The Haar law on
`Dilation^r(E)` is the law of `(U ⊗ I)V₀`, `U` Haar on `U_r`, for any dilation `V₀`; the identity
holds for every `V₀`. -/
theorem theorem_3_1 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hr : 0 < r)
    (hτ : d1 ≤ r * d2) (n : ℕ) {ι : Type} (T : ParTester (Fin d1) (Fin d2 × Fin r) n ι) :
    ∃ T' : ParTester (Fin d1) (Fin d2) n (Option ι),
      ∀ E ∈ QChan r d1 d2, ∀ V0 ∈ Dilation r E, ∀ i : ι,
        outcomeProb T'.T E (some i) = dilExp V0 (fun W => outcomeProb T.T (isoChan W) i) := by sorry

end ChanTomoPT
