-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelZeroBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:23:23.253324+00:00
-- url     : https://prove2.me/submissions/d26927ab-63da-428e-9484-2b659cdb2a3c

import Mathlib
import Theorems.hex_af.hex_85.Thm_Kyprianou_Ch06_Bridges_labelLeZeroEqV2
import Theorems.hex_61.hex_18.Thm_Kyprianou_Ch06_Bridges_labelPosLeDisjointV2
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} : ({a : NNReal × E | a.1 ≤ 0} = {a : NNReal × E | a.1 = 0}) ∧
    Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by
  exact ⟨Kyprianou.Ch06.Bridges.labelLeZeroEqV2,
    Kyprianou.Ch06.Bridges.labelPosLeDisjointV2⟩
