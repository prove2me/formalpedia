-- Prove2me | Theorems.hex_37.hex_73.Thm_Kyprianou_Ch10_Grey_grey_finite_tail_gives_common_positive_zero_time
-- name    : Kyprianou.Ch10.Grey.grey_finite_tail_gives_common_positive_zero_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:02:03.982305+00:00
-- url     : https://prove2.me/theorems/3773fc57-380e-514a-93d4-18e1834901e7
-- title:
--   Grey’s finite tail gives a common time with positive probability of zero mass
-- statement:
--   Move the cutoff into the positive tail of the mechanism. Choose an observation time exceeding the finite reciprocal tail, which uniformly bounds cumulants and therefore gives positive zero mass for each starting population.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity MechanismGrows inversePositiveMechanism)

theorem Kyprianou.Ch10.Grey.grey_finite_tail_gives_common_positive_zero_time {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T)
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) :
    ∃ t : Time, 0 < t ∧ ∀ x : Time, 0 < Y.law x {w | Y.process t w = 0} := by sorry
