-- Prove2me | Theorems.hex_10.hex_46.Thm_herglotzWave_finset_sum
-- name    : herglotzWave_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:14.950151+00:00
-- url     : https://prove2.me/theorems/1046b1cd-939e-5b92-9f91-1bc2d6496923
-- title:
--   herglotz Wave finset sum: herglotz Wave finset sum
-- statement:
--   The herglotz Wave finset sum construction uses the herglotz Wave finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2369-L2372
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2369-L2372

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotzWave_finset_sum (k : ℝ) (s : Finset ℤ) (c : ℤ → ℂ) (a : ℤ → CircFun) (z : ℂ) :
    herglotzWave k (∑ n ∈ s, c n • a n) z = ∑ n ∈ s, c n * herglotzWave k (a n) z := by sorry
