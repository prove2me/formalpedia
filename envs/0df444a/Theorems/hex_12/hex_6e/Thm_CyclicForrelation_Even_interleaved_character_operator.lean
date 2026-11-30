-- Prove2me | Theorems.hex_12.hex_6e.Thm_CyclicForrelation_Even_interleaved_character_operator
-- name    : CyclicForrelation.Even.interleaved_character_operator
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T21:39:22.693173+00:00
-- url     : https://prove2.me/theorems/126e8ab3-1021-48c1-bd92-f704742c0168
-- title:
--   Operator form of the cyclic product when every other oracle is a character: $W=H^{\otimes n}\big(\prod_iP_{a_i}D_{f_{2i+1}}\big)H^{\otimes n}$
-- statement:
--   Let $N=2^n$, $m\ge0$, and let $f_0,\dots,f_{2m-1}$ be sign functions on $\mathbb F_2^n$ whose even-position members are characters, $f_{2i}=\chi_{a_i}$ with $\chi_a(x)=(-1)^{a\cdot x}$. Let $P_a$ be the translation matrix $P_a(x,y)=[x=y+a]$, and write $H=H^{\otimes n}$. Then
--   $$D_{f_0}H\,D_{f_1}H\cdots D_{f_{2m-1}}H\;=\;H\Big(\prod_{i=0}^{m-1}P_{a_i}D_{f_{2i+1}}\Big)H ,$$
--   with the product in increasing order of $i$.
--
--   This is the operator form of the calculation behind Proposition 3 and Eq. (12). It follows from the intertwining relation $D_{\chi_a}H=HP_a$, which holds because $(-1)^{x\cdot(y+a)}=(-1)^{x\cdot y}(-1)^{a\cdot x}$. Grouping the factors in consecutive pairs and cancelling $HH=I$ between pairs gives the result.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 2.1, Proposition 3 and the proof of Theorem 4 (pp. 10–11); operator reformulation of the Fourier calculation there.

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even

/-- If the oracles at even (zero-based) positions are characters χ_{a_i}, then the ordered
cyclic product equals H (∏_i P_{a_i} D_{f_{2i+1}}) H, where P_a(x,y) = [x = y + a]. -/
theorem interleaved_character_operator (n m : ℕ) (f : OracleTuple n (2 * m))
    (a : Fin m → Cube n)
    (ha : ∀ i : Fin m, f ⟨2 * i.val, by have := i.isLt; omega⟩ = characterBit (a i)) :
    cyclicOperator f = hadamard n *
      ((List.finRange m).map (fun i : Fin m =>
        (Matrix.of fun x y : Cube n => if x = y + a i then (1 : ℝ) else 0) *
          phaseOracle (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩))).prod * hadamard n := by sorry

end CyclicForrelation.Even
