-- Prove2me | Theorems.hex_42.hex_cd.Thm_ChanTomoPT_lemma_5_17
-- name    : ChanTomoPT.lemma_5_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:58:50.256717+00:00
-- url     : https://prove2.me/theorems/42cd8d7d-5bf6-58a6-88c3-9a50fb6a24f7
-- title:
--   Lemma 5.17 — exp(rd1d2/307201) unitaries with (1/d1)‖tr_anc(|V₀⟩⟩(⟨⟨U_xΔ|−⟨⟨U_yΔ|))‖₁ ≥ 1/2000
-- statement:
--   There is a finite $M\subseteq\mathbb U_{r(d_2-\chi)}$ with $|M|\ge\exp(rd_1d_2/307201)$ such that $\frac1{d_1}\|\operatorname{tr}_{anc}(|V_0\rangle\!\rangle(\langle\!\langle U_x\Delta|-\langle\!\langle U_y\Delta|))\|_1\ge1/2000$ for $U_x\ne U_y\in M$.
--
--   Differences from the source:
--   - reading: the Section 5.4 construction with its standing assumptions → d2 ≥ 2, d1 + r ≤ r d2, d1 < r, 2r ≤ d1 d2 (55), ε ∈ (0, 1/2); reason: section standing assumptions (55) and the subsection regime are binders (trap 19)
--   - reading: stated inside a theorem proof without hypotheses → ε ≤ 1/4000 (Theorem 5.16); reason: a lemma stated inside a proof inherits that theorem's hypotheses
--   - reading: a Kraus family {K_i} given by Lemma 7.5 → stated for every family satisfying (141); reason: the proof uses only (141)
--   - reading: isometry Δ fixed arbitrarily → stated for every isometry Δ; reason: the page fixes an arbitrary one; the claim holds for each
--   - encoding: positive integers d1, d2, r → hypotheses 0 < d1, 0 < d2, 0 < r; reason: Lean natural numbers include 0; the paper's dimensions are positive
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Lemma 5.17, p. 61

import Mathlib
import Definitions.hex_96.hex_0a.Def_ChanTomoPT_choi
import Definitions.hex_21.hex_8a.Def_ChanTomoPT_Sec54
import Definitions.hex_d8.hex_e9.Def_ChanTomoPT_QChan

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Lemma 5.17** (arXiv:2604.17369v2, Lemma 5.17, p. 61; inside the proof of Theorem 5.16,
carrying its `ε ≤ 1/4000`). There is a finite `M ⊆ U_{r(d2−χ)}` with
`|M| ≥ exp(r d1 d2 / 307201)` such that for all `U_x ≠ U_y ∈ M`
`(1/d1) ‖tr_anc(|V₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))‖₁ ≥ 1/2000` (143).

The §5.4 regime (`d2 > 1`, `d1 + r ≤ r d2`, `d1 < r`), the standing assumption (55) `r ≤ d1 d2 / 2` and `ε ∈ (0, 1/2)` are hypotheses; `χ = ⌈r/d1⌉`; `{K_i}` is any family satisfying (141) (Lemma 7.5 supplies one; `V₀ = ∑_i |i⟩_anc ⊗ K_i`) and `Δ : H_A → H_B[χ+1 : d2] ⊗ H_anc` any isometry (the page fixes an arbitrary one); `U` ranges over `U_{r(d2−χ)}`. -/
theorem lemma_5_17 (d1 d2 r : ℕ) (hd1 : 0 < d1) (hd2 : 2 ≤ d2) (hlo : d1 + r ≤ r * d2) (hrd : d1 < r)
    (h55 : 2 * r ≤ d1 * d2) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (K : Fin r → Matrix (Fin (chi54 d1 r)) (Fin d1) ℂ) (hK : IsKraus141 d1 r (chi54 d1 r) ε K)
    (Δ : Matrix (Fin (d2 - chi54 d1 r) × Fin r) (Fin d1) ℂ) (hΔ : IsIsometry Δ) (hε : ε ≤ 1 / 4000) :
    ∃ M : Finset (Matrix.unitaryGroup (Fin (d2 - chi54 d1 r) × Fin r) ℂ),
      Real.exp ((r : ℝ) * d1 * d2 / 307201) ≤ M.card ∧
      ∀ Ux ∈ M, ∀ Uy ∈ M, Ux ≠ Uy → (1 : ℝ) / 2000 ≤
        WildeQIT.traceNorm (trAncDiff (V0_54 (d2 := d2) K) (UDelta54 (chi54 d1 r) Δ Ux)
          (UDelta54 (chi54 d1 r) Δ Uy)) / d1 := by sorry

end ChanTomoPT
