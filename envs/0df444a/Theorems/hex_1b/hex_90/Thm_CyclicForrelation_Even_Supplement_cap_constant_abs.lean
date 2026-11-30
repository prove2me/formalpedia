-- Prove2me | Theorems.hex_1b.hex_90.Thm_CyclicForrelation_Even_Supplement_cap_constant_abs
-- name    : CyclicForrelation.Even.Supplement.cap_constant_abs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:36:50.420708+00:00
-- url     : https://prove2.me/theorems/1b9031ef-c3f4-5f32-a955-24116b150433
-- title:
--   Lemma 7: $|c_n|=1/2$ ($n$ even), $1/\sqrt2$ ($n$ odd)
-- statement:
--   Let $G=\mathbb F_2^n$, $N=2^n$, $H$ the normalized Hadamard matrix, $Q(x)=(-1)^{\sum_{i<j}x_ix_j}$, and $\chi_\eta$ the character with $\eta=1^n$ if $n\equiv1\pmod 4$ and $\eta=0$ otherwise. Let $c_n=\frac1N\operatorname{Tr}(D_QH D_QH D_{Q\chi_\eta}H)$. For every $n\ge1$,
--   $$|c_n|=\begin{cases}1/2,&n\text{ even},\\ 1/\sqrt2,&n\text{ odd}.\end{cases}$$
--
--   The three-Hadamard quadratic cap therefore has a trace bounded away from zero, which lets Theorem 8 transfer the even-cycle hard distribution to odd cycles while keeping a constant trace gap.
--
--   **Formalization Note** For $n=0$ the trace is $c_0=1$, so the lemma is stated for $n\ge1$ as in the source's setting.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 13, Lemma 7.

import Definitions.hex_ab.hex_90.Def_CyclicForrelation_Even_Supplement_quadraticCap

namespace CyclicForrelation.Even.Supplement

/-- Lemma 7: for n ≥ 1, |c_n| = 1/2 if n is even and 1/√2 if n is odd. -/
theorem cap_constant_abs (n : ℕ) (hn : 1 ≤ n) :
    |capConstant n| = if n % 2 = 0 then 1 / 2 else 1 / Real.sqrt 2 := by sorry

end CyclicForrelation.Even.Supplement
