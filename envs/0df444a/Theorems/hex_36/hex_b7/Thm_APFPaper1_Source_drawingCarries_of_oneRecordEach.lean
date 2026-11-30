-- Prove2me | Theorems.hex_36.hex_b7.Thm_APFPaper1_Source_drawingCarries_of_oneRecordEach
-- name    : APFPaper1.Source.drawingCarries_of_oneRecordEach
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-22T13:39:51.8373+00:00
-- url     : https://prove2.me/theorems/36b70df1-23c4-43d6-bdee-feba8c3a5268
-- title:
--   drawingCarries of oneRecordEach
-- statement:
--   Scope and conditions: On supplied protocol data, OneRecordEach is equivalent to KeepingDraws, and gives drawing monotonicity. The assigned record is a set, not necessarily a singleton or uniquely assigned. Feasible families have a protocol minimizing the natural-number count of kept records. With an exact nonnegative epsilon-per-record bill, that protocol attains the task infimum; with positive epsilon and support novelty, a feasible marginal step costs at least epsilon, yielding the declared MarginalFloor predicate. These implications do not certify the physical bill or current B06 typing, and do not derive B05 without their explicit bill premise.
--
--   Exact source statement:
--
--   theorem drawingCarries_of_oneRecordEach
--       (h : OneRecordEach maintained sufficient usesToRealize) :
--       DrawingCarries maintained sufficient usesToRealize
--
--   Source parameters:
--
--   variable {D P R Record : Type*}
--   variable (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
--     (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
-- source:
--   ['Theorems.Thm_APFPaper1_one_record_each_and_the_floor_from_the_bill:174; USB pullbacks v58 batch B; SHA-256 ff8d45da4cfb73de5f0fe978e894c202fee211fbe350103befd119f5f55862cf']

import Definitions.hex_85.hex_cd.Def_APFPaper1_OneRecordEach
import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2
set_option autoImplicit false
universe apfNative_u_1 apfNative_u_2 apfNative_u_4

theorem APFPaper1.Source.drawingCarries_of_oneRecordEach :
∀ {D : Type apfNative_u_1} {P : Type apfNative_u_2} {Record : Type apfNative_u_4}
  (maintained : P → Set.{apfNative_u_4} Record) (sufficient : P → Set.{apfNative_u_4} Record → D → Prop)
  (usesToRealize : P → D → Set.{apfNative_u_4} Record → Prop)
  (h :
    @APFPaper1.Source.OneRecordEach.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
      usesToRealize),
  @APFPaper1.Source.DrawingCarries.{apfNative_u_1, apfNative_u_2, apfNative_u_4} D P Record maintained sufficient
    usesToRealize := by sorry
