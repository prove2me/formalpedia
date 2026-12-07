-- Prove2me | solution 2 for MarkovProcess.FiniteOrderedTimes.restrictPath_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:00:18.420806+00:00
-- url     : https://prove2.me/submissions/e19a595f-dbab-4d07-b3fd-b72e7b8df367

import Definitions.hex_bc.hex_58.Def_MarkovProcess_V3H_Time_FiniteOrderedTimes_717796dd
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Fin.Basic

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite ordered time families

This file provides increasing finite families of nonnegative times and the elementary operations
for restricting such families and their coordinate paths along order embeddings.  It is an
ordinary finite-dimensional API and makes no probability-law or stochastic-process claim.
-/

namespace MarkovProcess



namespace FiniteOrderedTimes









































end FiniteOrderedTimes

end MarkovProcess


open MarkovProcess
open MarkovProcess.FiniteOrderedTimes
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Finite ordered time families

This file provides increasing finite families of nonnegative times and the elementary operations
for restricting such families and their coordinate paths along order embeddings.  It is an
ordinary finite-dimensional API and makes no probability-law or stochastic-process claim.
-/











































open MarkovProcess.FiniteOrderedTimes in

@[simp]
theorem solution {n : ℕ} (e : Fin 0 ↪o Fin n) {α : Type*}
    (path : Fin n → α) : restrictPath e path = emptyPath α := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | simp
