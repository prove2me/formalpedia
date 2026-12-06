-- Prove2me | Theorems.hex_2c.hex_c5.Thm_ssc_tm_product_round
-- name    : ssc_tm_product_round
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:43.18691+00:00
-- url     : https://prove2.me/theorems/2cc56432-5a31-5c42-ba2c-e70bfe3fafe4
-- title:
--   A shift-and-add round halves the multiplier and preserves the modular product invariant
-- statement:
--   One round of the 88-state single-tape machine takes exactly nine times the width plus three transitions. The two sweeps preserve the multiply-and-accumulate value modulo two to the width.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix D, binary arithmetic

import Definitions.hex_c5.hex_61.Def_SscProduct
import Mathlib.Data.Nat.Log

theorem ssc_tm_product_round (rows : List Ssc.ProductRow) (L suffix : List Ssc.Symbol) (base : ℤ) :
    let out := Ssc.productPass rows
    let hi := base+3*(rows.length:ℤ)+1
    let finish := Ssc.productCfg 7 out.2.1 out.2.2 false L (.sep::Ssc.productWord out.1++ .sep::suffix) base
    Ssc.Segment Ssc.productRoundMachine base hi
      (Ssc.productCfg 0 false false false L (.sep::Ssc.productWord rows++ .sep::suffix) base) (9*rows.length+3) finish ∧
    Turing.TM0.step Ssc.productRoundMachine finish.1=none ∧
    out.1.length=rows.length ∧ Ssc.productY out.1=Ssc.productY rows/2 ∧
    (out.2.2=true ↔ 0<Ssc.productY out.1) ∧
    (Ssc.productA out.1+Ssc.productX out.1*Ssc.productY out.1)%(2^rows.length)=
      (Ssc.productA rows+Ssc.productX rows*Ssc.productY rows)%(2^rows.length) := by sorry
