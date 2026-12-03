-- Prove2me | Theorems.hex_0b.hex_dc.Thm_HKOT23_BHH_word_multiplicity_indicator_mem_tensor_span
-- name    : HKOT23.BHH.word_multiplicity_indicator_mem_tensor_span
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:03.460647+00:00
-- url     : https://prove2.me/theorems/0bdc7164-e8b8-56e5-b921-77214e6d2b93
-- title:
--   Word-multiplicity indicators lie in the span of pure tensors
-- statement:
--   Let $K$ be a finite set, $r\in\mathbb N$, and let $a:K\to\mathbb N$ be a finitely supported multiplicity function. For a word $w:\{0,\ldots,r-1\}\to K$, let $m_w(q)$ count the occurrences of $q$. The indicator function of the multiplicity class $a$ satisfies
--   $$\mathbf1_{\{w:m_w=a\}}\in\operatorname{span}_{\mathbb C}\left\{w\longmapsto\prod_{i=0}^{r-1}x(w_i):x\in\mathbb C^K\right\}.$$
--
--   This establishes that symmetric word-class vectors belong to the span of repeated pure tensors, a spanning step in the Schur–Weyl analysis.
-- source:
--   Local proved source: [Solutions/HKOT23SymmetricTensorSpan.lean, lines 18–38](/home/krivi/internship/lean/Solutions/HKOT23SymmetricTensorSpan.lean:18) (source module Solutions.HKOT23SymmetricTensorSpan). Local finite-dimensional Schur–Weyl/commutant derivation for BHH16 Lemma 17; BHH16, https://arxiv.org/pdf/1208.0692v4, supporting the HKOT23 Appendix C program, https://arxiv.org/pdf/2302.14066v2.

import Definitions.hex_1f.hex_a0.Def_HKOT23Verified_HKOT23SymmetricTensorSpan
import Mathlib
import Theorems.hex_61.hex_ab.Thm_HKOT23_BHH_polynomial_coefficient_mem_eval_span
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.word_multiplicity_indicator_mem_tensor_span {K : Type*}
    [Fintype K] [DecidableEq K] (r : ℕ) (a : K →₀ ℕ) :
    (fun w : Fin r → K => if HKOT23.BHH.wordMultiplicity w=a then (1:ℂ) else 0) ∈
      Submodule.span ℂ (Set.range (fun x : K → ℂ => fun w : Fin r → K => ∏ i,x (w i))) := by sorry
