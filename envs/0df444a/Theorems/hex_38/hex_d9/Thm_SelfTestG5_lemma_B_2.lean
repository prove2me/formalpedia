-- Prove2me | Theorems.hex_38.hex_d9.Thm_SelfTestG5_lemma_B_2
-- name    : SelfTestG5.lemma_B_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T03:37:51.217037+00:00
-- url     : https://prove2.me/theorems/38d9a7b7-990e-59b4-bd9b-ecc315c45ed1
-- title:
--   Lemma B.2 (Conjugation of the label projections) — $F$, $G$ nearly swap Bob's label projections: $400\delta$, $400\delta$, $800\delta$
-- statement:
--   In the setting of Lemma B.1, for every $i\in\{0,1,2,3\}$:
--
--   $$\|(FQ_iF-Q_{i\oplus1})\Omega\|\le400\delta,\qquad\|(GQ_iG-Q_{i\oplus2})\Omega\|\le400\delta\quad\text{(B.20)},\qquad\|(FGQ_iGF-Q_{i\oplus3})\Omega\|\le800\delta\quad\text{(B.21)},$$
--
--   where $F$, $G$ are Bob's reflections (B.6), $i\oplus1$ and $i\oplus2$ change the last and the first binary digit of $i$, and $i\oplus3=(i\oplus1)\oplus2$.
--
--   Differences from the source:
--   - encoding: a projective strategy with a fixed normalized purification $\Omega$ → projective measurement families (Hermitian idempotent matrices summing to $I$) on arbitrary finite $H_A$, $H_B$ and a unit vector $\Omega\in(H_A\otimes H_B)\otimes H_E$; reason: every unit vector purifies its own reduced state, so this is the same family of instances
--   - generalization: $\delta=\sqrt{12\varepsilon}$ for the strategy's $\varepsilon\in[0,1]$ with the loss bound (B.1) → any real $\delta\ge0$ with $\sum_{w=0}\|A_{xa}B_{yb}\Omega\|^2\le\delta^2$; reason: taking $\delta=\sqrt{12\varepsilon}$ gives the paper's statement; the proof uses only (B.1), as the Appendix B preamble says
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Lemma B.2, p. 19

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game
import Definitions.hex_bc.hex_a2.Def_SelfTestG5_Extraction
import Definitions.hex_fa.hex_47.Def_SelfTestG5_Circuit

open Matrix
open scoped Kronecker

namespace SelfTestG5

/-- **Lemma B.2 (Conjugation of the label projections)** (arXiv:2609.24349v1, p. 19). In the
setting of Lemma B.1 (projective strategy, normalized `Ω`, `δ ≥ 0` with (B.1)), for every
`i ∈ {0, 1, 2, 3}`:
`‖(F Q_i F − Q_{i⊕1})Ω‖ ≤ 400δ`, `‖(G Q_i G − Q_{i⊕2})Ω‖ ≤ 400δ` (B.20) and
`‖(FG Q_i GF − Q_{i⊕3})Ω‖ ≤ 800δ` (B.21), where `F`, `G` are Bob's reflections (B.6), `i ⊕ 1`
and `i ⊕ 2` change the last and the first binary digit of `i`, and `i ⊕ 3 = (i ⊕ 1) ⊕ 2`. -/
theorem lemma_B_2 {ιA ιB ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιE] [DecidableEq ιE]
    (A : Fin 4 → Fin 5 → Matrix ιA ιA ℂ) (B : Fin 3 → Fin 5 → Matrix ιB ιB ℂ)
    (hA : IsPVMFamily A) (hB : IsPVMFamily B) (Ω : (ιA × ιB) × ιE → ℂ) (hΩ : vnorm Ω = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hloss : lossSum A B Ω ≤ δ ^ 2) :
    ∀ i : Fin 4,
      vnorm (bobOp (reflF B * labelQ B i.castSucc * reflF B - labelQ B (xor1 i).castSucc) *ᵥ Ω)
          ≤ 400 * δ ∧
      vnorm (bobOp (reflG B * labelQ B i.castSucc * reflG B - labelQ B (xor2 i).castSucc) *ᵥ Ω)
          ≤ 400 * δ ∧
      vnorm (bobOp (reflF B * reflG B * labelQ B i.castSucc * reflG B * reflF B -
          labelQ B (xor3 i).castSucc) *ᵥ Ω) ≤ 800 * δ := by sorry

end SelfTestG5
