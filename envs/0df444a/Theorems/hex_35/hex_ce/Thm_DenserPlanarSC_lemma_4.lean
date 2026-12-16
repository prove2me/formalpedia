-- Prove2me | Theorems.hex_35.hex_ce.Thm_DenserPlanarSC_lemma_4
-- name    : DenserPlanarSC.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:11.40048+00:00
-- url     : https://prove2.me/theorems/35ce2d94-84fd-5a41-92ae-94cd7db35ffb
-- title:
--   Lemma 4 — phase kickback: every $b$-bit adder maps $|x\rangle|\mathcal F_b\rangle$ to $e^{i2\pi x/2^b}|x\rangle|\mathcal F_b\rangle$
-- statement:
--   Let $b>0$ and let $A$ be any $b$-bit quantum-quantum adder, i.e. any matrix with $A|x\rangle_a|j\rangle_{\mathcal F}=|x\rangle_a|(j+x)\bmod2^b\rangle_{\mathcal F}$ for all $x,j\in[0,2^b)$. Then for every $x\in[0,2^b)$, with $|\mathcal F_b\rangle=2^{-b/2}\sum_je^{-2\pi ij/2^b}|j\rangle$,
--   $$A|x\rangle_a|\mathcal F_b\rangle_{\mathcal F}=|x\rangle_a\,2^{-b/2}\sum_{j=0}^{2^b-1}e^{-2\pi ij/2^b}|(j+x)\bmod2^b\rangle_{\mathcal F}=e^{i2\pi x/2^b}|x\rangle_a|\mathcal F_b\rangle_{\mathcal F}\qquad\text{(E3)}.$$
--
--   Differences from the source:
--   - reading: $\mathrm{GRAD}_{a,\mathcal F}$ "can be implemented by any $b$-bit quantum-quantum adder" → both equalities of (E3) for every matrix $A$ with the adder's action on basis states; reason: this is the formal content of the clause; (E3) depends only on the adder's basis action
--   - encoding: $b$-qubit registers in binary → registers indexed by the values $0,\dots,2^b-1$, addition in $\mathbb Z/2^b$; reason: the binary encoding is a bijection; no instance changes
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 4, p. 87

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace DenserPlanarSC

/-- **Lemma 4** (Phase gradient addition and subtraction), arXiv:2605.30455v1, p. 87, eq. (E3).

For every `b > 0`, every `b`-bit quantum-quantum adder `A` (any matrix with
`A|x⟩|j⟩ = |x⟩|(j + x) mod 2^b⟩`) and every `x ∈ [0, 2^b)`:
`A |x⟩_a|F_b⟩_F = |x⟩_a 2^{-b/2} Σ_j e^{-2πij/2^b} |(j + x) mod 2^b⟩_F = e^{i2πx/2^b} |x⟩_a|F_b⟩_F`. -/
theorem lemma_4 (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (x : Fin (2 ^ b)) :
    A *ᵥ addrTimesF b x =
        (fun yk : Fin (2 ^ b) × Fin (2 ^ b) =>
          (if yk.1 = x then 1 else 0) *
            ∑ j : Fin (2 ^ b), fourierState b j * (if yk.2 = j + x then 1 else 0)) ∧
      A *ᵥ addrTimesF b x = kickPhase b x • addrTimesF b x := by sorry

end DenserPlanarSC
