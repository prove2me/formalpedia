-- Prove2me | Theorems.hex_05.hex_34.Thm_StudentTeacher976_Adaptivity_sublinear_size_gap_eventually_negative_with_margin
-- name    : StudentTeacher976.Adaptivity.sublinear_size_gap_eventually_negative_with_margin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:19:17.710634+00:00
-- url     : https://prove2.me/theorems/05344f45-3f89-59a1-ae3a-7e35164cd4e1
-- title:
--   Eventually negative size gaps with any fixed margin
-- statement:
--   Let $g:\mathbb N\to\mathbb N$ be any function and let $\varepsilon>0$ be real, with
--
--   $$
--   g(s)\le s^{1-\varepsilon}\qquad(s\ge1).
--   $$
--
--   Fix a positive integer $n$ and any natural constant $C$. There is a positive threshold $B$ such that
--
--   $$
--   g(nk)+C<k\qquad\text{for every }k\ge B.
--   $$
--
--   Equivalently, the signed gap $h_n(k)=g(nk)-k$ eventually lies below $-C$. The threshold may depend on $n$ and $C$. This gives Appendix A's eventual negative endpoint as a statement about natural numbers; the arbitrary fixed margin strengthens its zero-margin form. No monotonicity or computational hypothesis is needed for this endpoint lemma.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, AppendixA p39, the normalized size-gap estimate and eventual negative endpoint; p40 finite crossing. Derived fixed-margin strengthening of the source eventual-negativity step.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false

theorem StudentTeacher976.Adaptivity.sublinear_size_gap_eventually_negative_with_margin (g : ℕ→ℕ) (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → (g s : ℝ)≤(s : ℝ)^(1-ε))
    (n : ℕ) (hn : 0<n) (C : ℕ) :
    ∃B : ℕ,0<B ∧ ∀k : ℕ,B≤k → g (n*k)+C<k := by sorry
