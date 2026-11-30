-- Prove2me | Theorems.hex_3d.hex_6d.Thm_StudentTeacher976_Adaptivity_uniform_raw_block_codec_at_exact_fixed_points
-- name    : StudentTeacher976.Adaptivity.uniform_raw_block_codec_at_exact_fixed_points
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:45:29.119896+00:00
-- url     : https://prove2.me/theorems/3d6d88a7-08cb-5478-bde0-ae1c176d86a3
-- title:
--   Uniform raw-block codec at any exact fixed point
-- statement:
--   Let $r:\mathbb N\to\mathbb N$ be any unary polynomial-time computable function. There are one polynomial-time encoder $E$ and one total polynomial-time decoder $D$, fixed before all tuple sizes and input data, with the following properties.
--
--   The encoder concatenates binary words. The decoder is the published raw-block decoder: at length $s$, its proposed block count is $r(\max(1,s))$, and it checks positive dimensions and divisibility before returning the blocks.
--
--   For any positive $n,k$ satisfying the exact fixed-point equation $k=r(nk)$, and any tuple $X$ of $k$ words of length $n$,
--
--   $$
--   |E(X)|=nk,\qquad D(E(X))=X.
--   $$
--
--   Conversely, if $D$ successfully returns a tuple $X$ on a raw word $x$, put
--
--   $$
--   k=r(\max(1,|x|)),\qquad n=|x|\mathbin{\mathrm{div}}k.
--   $$
--
--   Then $n,k>0$, $X$ has exactly $k$ blocks of length $n$, and
--
--   $$
--   E(X)=x.
--   $$
--
--   Thus successful decoding preserves the entire raw input. Repeated blocks are allowed. The resource function is required only to be polynomial-time computable; the round-trip statement is conditional on the displayed positive exact fixed point.
--
--   **Formalization Note** The decoder is a total function into an optional tuple, with successful output represented by `some X`. Positive construction lengths make the published length-one resource convention agree with $r(nk)$.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3 p19, raw block input length m=n*k with k=r(m), and AppendixA pp39–40 exact size equations. Derived generic implementation interface for the published raw concatenation/block decoder, including complete-input success soundness.

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle Turing.MultiTapeTM StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_raw_block_codec_at_exact_fixed_points (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃(E : List Word→Word)(D : Word→Option (List Word)),
      ComputableTidilyInPolyTime E (encList encBits) encBits ∧
      ComputableTidilyInPolyTime D encBits (encOption (encList encBits)) ∧
      (∀X : List Word,E X=X.flatten) ∧ (∀x : Word,D x=blockInput r x) ∧
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        ∀X : List Word,TupleShape n k X → (E X).length=n*k ∧ D (E X)=some X) ∧
      ∀x : Word,∀X : List Word,D x=some X →
        0<x.length/resource r x.length ∧ 0<resource r x.length ∧
        TupleShape (x.length/resource r x.length) (resource r x.length) X ∧ E X=x := by sorry
