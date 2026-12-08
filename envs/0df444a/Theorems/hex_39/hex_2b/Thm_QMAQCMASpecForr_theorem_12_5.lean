-- Prove2me | Theorems.hex_39.hex_2b.Thm_QMAQCMASpecForr_theorem_12_5
-- name    : QMAQCMASpecForr.theorem_12_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:22.950593+00:00
-- url     : https://prove2.me/theorems/392b64b6-74e1-5baf-af4b-b8f5366d5966
-- title:
--   Theorem 12.5 (corrected: K_x = Z̃^{1−x}X̃^x in (97)) (p. 60): polynomial approximation of the post-query state
-- statement:
--   There is an absolute constant $C$ such that for every $T$-query algorithm and every $\iota>0$ there is a family of polynomials $\mathrm{AKraus}_{\mathbf x}$ in the operators $\tilde G^2_{y_i}$ (depending on $\mathbf x$ and $|\mathbf b|$, not on $\mathbf y$) of degree at most $Cn^2T^5\max(1,\ln T)\max(1,\ln(1/\iota))^2$ (121) such that $\||\psi_{PQ}\rangle-|\psi_{\mathrm{AKraus}}\rangle\|\le\iota$ (122).
--
--   Differences from the source:
--   - reading: O(n^2 T^5 ln(T) ln^2(1/iota)) → at most C * n^2 T^5 ln(T) ln^2(1/iota) with one absolute constant C, ln x replaced by max(1, ln x); reason: Section 5.1 defines O(.) for one-variable functions only; the constant must not depend on the other parameters (it is applied uniformly in the proofs)
--   - reading: 'a family of polynomials AKraus_x in the operators G~^2_{y_i}' → polynomials P(|b|, x) in |b| variables, independent of y, evaluated at G~^2_{y^b_1}, …, G~^2_{y^b_|b|}; reason: Definition 12.3; the proof takes AKraus from Lemma 12.11, which does not depend on y
--   - encoding: |psi_PQ> given by the expansion (99) → the product form (96) O A ... O A |0>|init>; reason: p. 54: (99) is the expansion of the state (96)
--   - correction: (97): K_x = (Z~^{1-x} + X~^x) → K_0 = Z~, K_1 = X~ (the product Z~^{1-x} X~^x); reason: evidence: only the product makes (97) equal to (92), which has Z~ (x)E_0 + X~ (x)E_1
--   - reading: products prod_{i=1}^{|b|} of the per-query factors (Section 5.1: i = 1 leftmost) → ordered as the queries act (the factor of the first query rightmost); reason: the order for which (99) is the expansion of (96); factors on the same U_y anticommute, so the order matters
--   - encoding: the algorithm's unitary A → a unitary matrix on {0,1} x {0,1}^n x W, W finite; reason: Part IV, p. 54
-- source:
--   arXiv:2511.09551v2, Theorem 12.5, p. 60

import Mathlib
import Definitions.hex_ba.hex_53.Def_QMAQCMASpecForr_Purify

set_option autoImplicit false

namespace QMAQCMASpecForr

open scoped BigOperators ComplexOrder
open Matrix Classical

/-- **Theorem 12.5 (Polynomial approximation of post-query state)** (arXiv:2511.09551v2, p. 60).
There is an absolute constant `C` such that for every `T`-query algorithm and every `ι > 0` there
is a family of polynomials `AKraus_𝐱` in the operators `G̃²_{y_i}` (depending on `𝐱` but not on
`𝐲`) of degree at most `C n² T⁵ max(1, ln T) max(1, ln(1/ι))²` (121) with
`‖|ψ_PQ⟩ − |ψ_AKraus⟩‖ ≤ ι` (122). -/
theorem theorem_12_5 :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ T : ℕ), 1 ≤ n → 1 ≤ ℓ → 1 ≤ T → ∀ ι : ℝ, 0 < ι →
      ∀ (W : Type) [Fintype W] [DecidableEq W] [Inhabited W]
        (A : Matrix (Reg n W) (Reg n W) ℂ), A ∈ Matrix.unitaryGroup (Reg n W) ℂ →
        ∃ P : (k : ℕ) → (Fin k → Bool) → MvPolynomial (Fin k) ℝ,
          (∀ k x, ((P k x).totalDegree : ℝ) ≤
            C * (n : ℝ) ^ 2 * (T : ℝ) ^ 5 * max 1 (Real.log T) *
              (max 1 (Real.log (1 / ι))) ^ 2) ∧
          vnorm (psiPQ (ℓ := ℓ) A T - psiPoly (T := T) A P) ≤ ι := by sorry

end QMAQCMASpecForr
